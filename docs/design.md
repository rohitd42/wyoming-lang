# Design

Wyoming is a systems language in the style of Rust. Functions carry contracts, the
compiler proves them, and a second check ties the proof to the machine code.

```
source ── parse, type check ──> MIR ── ownership check, goals ──> proofs ── kernel
                                 │
                                 ├── translate ──────────────> LLVM IR ┐
                                 └── generate ──> x86-64 ELF           ├ proof-compiler
                                                     └── decode, lift ─┘
```

## Principles

1. **Small trusted parts.** Whatever searches for proofs or generates code may be
   wrong. What it produces is checked by something simpler.
2. **Refuse what is not covered.** A feature that the proofs do not handle is a compile
   error. It is never accepted with a weaker meaning.
3. **MIR is the meaning.** The surface language is defined by its translation to MIR.
   `wyo run` executes MIR directly, and the tests compare it with everything else.

## Values and contracts

Contracts speak about mathematical values. An integer of any width is an integer, a
slice or array is a finite sequence, a struct or enum is a datatype. A shared reference
is the value it points to. A mutable reference is a pair: the value now, and the value
when the borrow ends. In a contract, `x.old` is the value at the call and `x.new` the
value at the end of the borrow.

## Obligations

`a + b` must be proven not to overflow and `a[i]` to be in bounds. Neither is tested at
run time. In files with `#![dialect(Rust)]` both are tested and panic, as in Rust.

| Written | Proven |
|---|---|
| nothing | no undefined behaviour and no output; may panic or run forever |
| `ensures` | the property holds if the function returns |
| `#[never_panics]` | also no panic |
| `#[total]` | also terminates |

## The argument

**Claim.** If `wyo build` writes a file without `--unproved`, then each run of it prints
what `main` prints in some run of the MIR, ends the same way, and keeps every contract,
unless the system stops it: for lack of stack or memory, on a failed read or write, or by a
signal.

1. *Ownership.* `borrow::solve` claims which locals hold a value and what each reference
   may lead to. `borrow::check` confirms that these claims follow from each other,
   statement by statement. So when a mutable reference is used, nothing else reaches its
   value, and a function can be described by values alone.
2. *Goals.* `goals` walks through each path of a function with symbolic values. Where MIR
   could fault, a call requires something, or a contract promises something, it leaves a
   goal. Loops are cut at their start: the invariant is proven on arrival and after each
   round, and otherwise everything that the loop may change is unknown. Calls are known
   by their contract only.
3. *Mutable references.* One is a pair: the value now, and the value it will have when the
   borrow ends, which is fixed in advance but unknown. When a reference goes away, both
   are the same. The lender continues with the second.
4. *The heap.* A `Box` has the value of what it holds, and a `Vec` that of its elements. Only
   the owner leads there, and it is used up when the memory is freed, so 1 covers this as
   well. Values are finite: a type without a finite value is refused. So `height` is a
   number, and recursion over what is inside of a value ends.
5. *Threads.* A function for a thread always ends, does no input or output, and gets and
   gives values without references. By 1, nothing else reaches what it owns. So whatever the
   order in which the processor carries out the steps of different threads, each reads what
   it wrote itself, and the result is that of a call. The only memory that threads share is
   the list of free blocks, which the runtime locks, and starting and joining a thread puts
   the steps before and after in order.
6. *Floats.* To the logic, each operation on floats is a function that nothing is known about,
   except for the range of its result. Going from one to an integer or back is one as well.
7. *Proofs.* A proof is a list of steps that change a set of facts, and ends when they
   contain `false`. The kernel carries out each step itself.
8. *Contracts hold together.* That a function keeps its contract may rest on the contracts
   of those it calls, also of itself. For a run that returns, this follows by induction on
   its length. For `#[total]` functions, what is in `decreases` gets smaller with each
   round and each recursive call.
9. *Machine code.* Next section.

## From MIR to bytes

The code generator is not trusted. After the executable is put together, `lift` reads it
back as Linux would load it, decodes each function, and says in LLVM IR what it does.
Then this is proven to equal `llvm`'s translation of the MIR, for all inputs. This is
translation validation: the claim is about this executable, not about the compiler.

- Functions are cut into pieces where paths meet and after calls (`pieces`). A piece ends by
  calling the one that comes next, so a loop is a function that calls itself. If every
  piece does the same on both sides, then so do any number of them in a row.
- Most pieces are equal by simple rules, such as the order of a sum. `same` goes through
  both sides at once and compares normal forms. proof-compiler gets what is left.
- Functions are compared one by one. A call becomes a call to something unknown, which
  does the same on both sides if it gets the same arguments, memory and output so far.
- `lift` keeps apart the memory that pointers may lead to and the slots of the frame that
  nothing points to. It gets a hint where the former is. Each part becomes an `alloca`, so
  leaving it is undefined, and undefined behaviour on one side only fails the comparison.
  `same` has a rule for this instead: the machine may only touch memory that the program
  touches as well.
- Memory is handed out by the runtime, which both sides call in the same order with the same
  sizes. That blocks do not overlap is not proven, but part of what the runtime is trusted
  for.
- A float is a word with its bits everywhere but inside of an operation. Each operation is
  a fixed row of instructions (`x64/float`), which the decoder knows as a whole. LLVM leaves
  open which NaN comes out and x86-64 does not, so for the comparison an operation is some
  function of its operands, in their order. That the row computes this function is trusted.
- A function for a thread gets and gives a `Box`, so an address is all that passes between
  threads. Its machine code is compared like any other. A call of what starts it counts as a
  call of the function itself: that this is the same is argued above, and that the runtime
  does it is trusted.
- Addresses in memory are numbers. A number may be used as an address, and then the two
  rules above decide whether that is fine.
- Conventions, such as that a `u8` fills its register with zeros, are not assumed. The
  translation of the machine code is undefined where one is broken.
- What `lift` does not know, it refuses: other instructions, jumps out of the function,
  moves of the stack, or registers whose value is not known on every path.
- Where MIR would fault, `llvm` may do anything. For a program without a fault, which is
  what the goals are for, the two mean the same.

## How the trusted parts are tested

| Part | Tested against |
|---|---|
| axioms, formulas | evaluation with random values |
| goals, contracts, prover | the interpreter, on random programs: what is proven has to be true in each run |
| goals, ownership | programs that try to prove something false, in `tests/refused` |
| ownership | certificates with one claim changed |
| MIR to LLVM IR | the interpreter, after compiling with clang |
| handing out memory | the interpreter, on programs that make and free blocks of many sizes, and with little memory |
| threads | the interpreter, which runs them one after the other, on programs whose threads all use the heap; also where Linux starts none |
| encoding | objdump, for every instruction with every register |
| operations on floats | the processor against the interpreter, bit for bit, on random and special numbers |
| machine code to LLVM IR | executables with one instruction or hint changed: if the change passes, the output has to stay the same |
| all of it | the output of examples, in the interpreter and natively |

Tests can miss mistakes. Three known gaps: no part is proven by a machine, there is only one
kernel, and nothing checks the interpreter itself except for the expected output in the
tests.
