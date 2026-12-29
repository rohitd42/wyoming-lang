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

## From MIR to bytes

The code generator is not trusted. After the executable is written, the bytes of each
function are decoded again, translated to LLVM IR, and compared with a direct
translation of the MIR by [proof-compiler](https://github.com/rohitd42/proof-compiler).
This is translation validation: the claim is about this executable, not about the
compiler for all inputs.
