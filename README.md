# Wyoming

A small systems language in the style of Rust. You write contracts, `wyo` proves them,
and a second proof ties the result to the bytes of the x86-64 Linux executable.

```rust
// The decimal digits of a number.
spec fn decimal(n: int) -> Seq<int> decreases { n } {
    if n < 10 { [48 + n] } else { decimal(n / 10) ++ [48 + n % 10] }
}

#[io]
#[total]
pub fn print_number(n: u64)
    ensures { output.new == output.old ++ decimal(n) }
    decreases { n }
{
    if n >= 10 {
        print_number(n / 10);
    }
    let digit = [48 + (n % 10) as u8];
    print!(&digit);
}
```

```
$ wyo build examples/hello.wyo
6 of 6 goals proven, 2 functions, 54.53ms
machine code of 2 of 2 functions proven, 12.03ms
wrote examples/hello
$ examples/hello
hello from wyoming, 2026
```

Change `>=` to `>` and nothing is built, because `print_number(10)` would print `0`.

This is an experiment, not a tool for production. It covers a small part of Rust and
its executables are slow.

## What a contract gives you

| Written | Proven |
|---|---|
| nothing | No undefined behaviour and no output. It may panic or run forever. |
| `ensures { .. }` | This holds if the function returns. |
| `#[never_panics]` | Also, it does not panic. |
| `#[total]` | Also, it ends. |

`a + b` has to be proven not to overflow and `a[i]` to be in bounds, so neither is
tested when the program runs. A file that starts with `#![dialect(Rust)]` tests both and
panics, as Rust does, and then often needs no contracts at all.

[docs/language.md](docs/language.md) describes the language. [examples](examples) has a
sort that is proven to be sorted and a permutation, a linked list, a binary search, and
others.

## Install

Linux on x86-64, with a recent stable Rust and `clang`:

```
cargo install --git https://github.com/rohitd42/wyoming-lang
```

```
wyo check FILE    prove that every function keeps its contract
wyo build FILE    check, compile, and prove that the machine code does the same
wyo run FILE      interpret main, noticing every fault
wyo mir FILE      show the program in the form that proofs are about
wyo llvm FILE     translate to LLVM IR, to compare it with other languages
```

## How it works

```
source ── parse, type check ──> MIR ── ownership check, goals ──> proofs ── kernel
                                 │
                                 ├── translate ──────────────> LLVM IR ┐
                                 └── generate ──> x86-64 ELF           ├ proof-compiler
                                                     └── decode, lift ─┘
```

1. A program becomes MIR, a graph of simple steps. Proofs are about MIR.
2. An ownership check like Rust's makes sure that a mutable reference is the only way to
   its value. So what remains to be proven is about plain values.
3. An automatic prover looks for a proof of each goal. It is not trusted: a small kernel
   goes through every step again.
4. The compiler writes an executable. It is not trusted either: the finished file is
   read back, each function is decoded and translated to LLVM IR, and
   [proof-compiler](https://github.com/rohitd42/proof-compiler) proves that this does
   the same as the MIR for every input.

If any proof is missing, `wyo build` writes no file. `--unproved` builds anyway, and
then nothing is promised.

## What you have to trust

The proofs are only as good as these parts, which are tested but not proven themselves:

- the kernel and the meaning of formulas (`src/kernel`, `src/logic`)
- the step from a function to its goals, and the ownership rules (`src/goals`,
  `src/spec`, `src/borrow.rs`)
- the translation from source to MIR, as far as you want to reason about the source
- the translation from MIR to LLVM IR, and from machine code to LLVM IR (`src/llvm`,
  `src/lift`, `src/ssa`, `src/x64.rs`)
- how functions are cut into pieces, and the direct comparison of two pieces
  (`src/pieces.rs`, `src/same`)
- proof-compiler and the Z3 solver, for what the direct comparison leaves open
- the runtime, some three hundred instructions that start and end the program and its
  threads, read, write, and hand out memory (`src/elf.rs`, `src/elf/heap.rs`,
  `src/elf/thread.rs`), Linux, and the processor

There is no proof, checked by a machine, that these parts fit together.
[docs/design.md](docs/design.md) gives the argument in words, and how each is tested.

A program that runs out of stack is killed by Linux, and one that runs out of memory ends
with exit code 71. The proofs rule out neither.

## What is missing

Programs that use these are refused, never accepted with a weaker meaning:

- modules
- threads that share memory, print, or might not end, and with them locks and atomics:
  a thread gets a value, and gives one back
- raw pointers: `unsafe` leaves out tests, but does not go around the ownership rules
- anything that happens at the same time in `async` code: `.await` runs the other function
  until it is done
- references on the heap, and types like `Rc` that share what they hold
- mutable references inside structs or enums, references to references, and names for
  lifetimes: what a function returns borrows all that its arguments borrow
- input and output other than `read!` and `print!`, which use the standard ones
- closures that capture values that are not `Copy`
- code that runs on drop

Nothing is known about the results of operations on floats, not even that `a + b == b + a`.
The prover handles linear arithmetic well and other arithmetic badly. It often needs a
lemma or an `assert` on the way.

The executables keep numbers in registers, and were between 1.1 and 4.5 times as fast as
those of `rustc -O0` on four small benchmarks. Against `rustc -O2` they were between just as
fast and 12 times slower: nothing is inlined, and no loop works on several elements at once.
A loop on floats was as fast as with `-O0` and 2.4 times slower than with `-O2`.

## Comparing with Rust

`wyo llvm` writes LLVM IR, which proof-compiler can compare with other languages. The
loop in [count.wyo](examples/count.wyo) is proven to do the same as this Rust, compiled
with `-O2`, for slices of any length:

```rust
readings.iter().filter(|r| **r > limit).count()
```

To do so yourself, put this in a `proof-compiler.toml`:

```toml
[language.wyoming]
extensions = ["wyo"]
ir = ["wyo", "llvm", "{input}", "-o", "{output}"]
```

```
$ proof-compiler check examples/count.wyo examples/count.rs
```

`wyo llvm` does not check contracts, so run `wyo check` first. A function with a
`requires` may differ from its twin for inputs that the contract rules out, as `middle` in
[numbers.wyo](examples/numbers.wyo) does.
