# The language

Wyoming looks like Rust and mostly means the same. This page covers what is there, and
what differs.

## Code

- **Types:** `u8` to `u64`, `i8` to `i64`, `usize`, `isize`, `f32`, `f64`, `bool`, `()`, arrays `[T; n]`,
  slices `&[T]` and `&mut [T]`, `&T`, `&mut T`, structs with named fields, enums, and
  generics over types. `Box<T>` and `Vec<T>` are on the heap.
- **Statements:** `let`, assignment, `if`, `match`, `while`, `for i in a..b`, `loop`,
  `break`, `continue`, `return`, `panic!()`, `print!("text")` and `print!(&bytes)`.
- **Methods, traits and closures:** `impl`, `trait`, and parameters like `f: F` with
  `F: Fn(u32) -> u32`. Each use gets its own copy, as in Rust.
- `wrapping_add`, `wrapping_sub` and `wrapping_mul` keep the lowest bits.

A value has to be used up unless its type says otherwise. `impl Copy for T {}` lets it be
copied and `impl Drop for T {}` lets it be forgotten.

`b'a'` is a byte as a `u8`.

## Contracts

```rust
#[total]
fn largest(s: &[u32]) -> u32
    requires { len(s) > 0 }
    ensures { forall |i: int| 0 <= i && i < len(s) ==> s[i] <= result }
{
    let mut best = s[0];
    for i in 1..s.len()
        invariant { forall |k: int| 0 <= k && k < i ==> s[k] <= best }
    {
        if s[i] > best {
            best = s[i];
        }
    }
    best
}
```

Contracts are about values: every integer is a number without limits, and a slice or array
is a sequence. They leave no trace in the executable.

| Written | Meaning |
|---|---|
| `result` | what the function returns |
| `x.old`, `x.new` | what `x: &mut T` leads to at the call, and when the borrow ends |
| `output.old`, `output.new` | everything printed before and after, in `#[io]` functions |
| `input.old`, `input.new` | everything read before and after, in `#[io]` functions |
| `len(s)`, `s[i]`, `s[a..b]`, `s ++ t`, `[a, b]` | sequences |
| `==>`, `forall \|i: int\| ..`, `exists \|i: int\| ..` | logic |
| `x is Some` | which variant an enum holds |

A mutable reference shows both of its values in a contract:

```rust
#[total]
fn add_one(n: &mut u32)
    requires { n.old < 1000 }
    ensures { n.new == n.old + 1 }
{
    *n += 1;
}

#[total]
fn main() {
    let mut a = 5u32;
    add_one(&mut a);
    proof { assert { a == 6 } }
}
```

## Loops

What a loop changes is forgotten at its start, except for what `invariant` says. In a
`#[total]` function a `while` loop needs `decreases`: a number that gets smaller each round
and starts at 0 or more. For `for` loops that is known.

## Types with a rule

Code that makes a value proves the rule, and code that gets one may rely on it. Such a
value cannot change in parts.

```rust
struct Range { lo: u32, hi: u32 } invariant { self.lo <= self.hi }
impl Copy for Range {}

#[total]
fn length(r: Range) -> u32
    ensures { result == r.hi - r.lo }
{
    r.hi - r.lo
}
```

## Unsafe code

In files that start with `#![dialect(Rust)]`, sums are tested for overflow and indices for
their range while the program runs, as in Rust. `unsafe { }` allows operations without such a
test. Each one leaves something to prove, so unlike in Rust, a mistake is an error:

| Written | Proven |
|---|---|
| `*s.get_unchecked(i)`, `*s.get_unchecked_mut(i) = x` | `i < len(s)` |
| `a.unchecked_add(b)`, and `sub` and `mul` | the result fits |
| `unreachable_unchecked()` | control never gets here |
| a call of an `unsafe fn` | what it `requires`, as for every function |

```rust
unsafe fn last(s: &[u32]) -> u32
    requires { len(s) > 0 }
    ensures { result == s[len(s) - 1] }
{
    *s.get_unchecked(s.len() - 1)
}

fn last_or(s: &[u32], other: u32) -> u32 {
    if s.len() > 0 { unsafe { last(s) } } else { other }
}
```

Without the first line, nothing is tested anyway and all of this has to be proven for the
usual `s[i]` and `a + b`. There are no raw pointers.

## Async functions

`f(x).await` runs an `async fn` until it is done, and `block_on(f(x))` does so in other
functions. There is no scheduler, and nothing else runs meanwhile, so this is a call, for
contracts as well. A call that nothing waits for is an error.

```rust
#[total]
async fn half(n: u32) -> u32
    ensures { result == n / 2 }
{
    n / 2
}

#[total]
async fn quarter(n: u32) -> u32
    ensures { result == n / 4 }
{
    let a = half(n).await;
    half(a).await
}

#[total]
fn main() {
    let n = block_on(quarter(100));
    proof { assert { n == 25 } }
}
```

## Threads

`spawn(f, x)` runs `f(x)` in a thread of its own and gives a `Thread<T>`. `join` waits for the
result. In contracts a thread is what it will give, so nothing is lost compared to a call:

```rust
#[total]
fn square(n: u32) -> u64
    ensures { result == n * n }
{
    (n as u64) * (n as u64)
}

#[total]
fn squares(a: u32, b: u32) -> u64
    requires { a <= 1000, b <= 1000 }
    ensures { result == a * a + b * b }
{
    let thread = spawn(square, a);
    let own = square(b);
    own + thread.join()
}
```

That is right because nobody can tell when `f` runs:

- `f` is `#[total]`, so it ends and does not panic.
- It does no input or output.
- What it gets and gives holds no references. What `x` owns belongs to the thread alone, as
  the caller cannot use a value that it gave away.

A `Thread` has to be used up, so every one is waited for, unless the program panics first.
Functions for threads take one value and are not generic. If Linux cannot start another
thread, `f` runs right away in the one that asked. [threads.wyo](../examples/threads.wyo) adds
up two lists at the same time.

## Input and output

`print!(bytes)` writes bytes. `read!(room)` waits for input, puts it at the start of a
`&mut [u8]`, and gives how many bytes came. That may be any number up to the length, and
is 0 at the end. If Linux cannot read or write, the program ends with exit code 74.

```rust
#[io]
fn first() -> u8
    ensures { len(input.new) > len(input.old) ==> result == input.new[len(input.old)] }
{
    let mut room = [0u8; 1];
    let n = read!(&mut room);
    room[0]
}
```

[upper.wyo](../examples/upper.wyo) proves something about all of its input.

## Floats

`f32` and `f64` work as in Rust, with `+ - * /`, comparisons, `as`, `sqrt`, `abs`, `is_nan`,
`to_bits` and `f64::from_bits`. Converting to an integer gives the closest one that fits, and
0 for a NaN.

In contracts, the same operations mean what the program computes, down to the last bit. The
proofs know nothing else about them: no rounding errors, and no laws. `a == b` in a contract
says that two floats have the same bits, and `float_eq(a, b)` is the `==` of the program,
which is false for a NaN and true for `0.0` and `-0.0`.

```rust
#[total]
fn share(part: f64, all: f64) -> f64
    ensures { all > 0.0 ==> result == part / all, !(all > 0.0) ==> result == 0.0 }
{
    if all > 0.0 { part / all } else { 0.0 }
}
```

What is proven around floats is everything else: that an index made from one is checked, that
a loop ends, how long a result is. [mandelbrot.wyo](../examples/mandelbrot.wyo) does that.

## The heap

`Box::new(x)` puts a value on the heap, and `*b` takes it out again, which frees the memory.
In contracts a `Box` is what it holds and a `Vec` is a sequence.

```rust
#[total]
fn evens(n: u32) -> Vec<u32>
    requires { n <= 1000 }
    ensures { len(result) == n, forall |i: int| 0 <= i && i < n ==> result[i] == 2 * i }
{
    let mut v: Vec<u32> = Vec::new();
    for i in 0..n
        invariant { len(v) == i, forall |k: int| 0 <= k && k < i ==> v[k] == 2 * k }
    {
        v.push(2 * i);
    }
    v
}
```

- A `Vec` has `push`, `len`, `v[i]`, `&v[a..b]` and `remove_last`, which needs one element to
  be there. It can be passed as a slice.
- Both have to be used up, so that no memory is lost: with `drop(v)`, with `*b`, or by giving
  them away. A `Vec` of values that may not be forgotten has to be empty for `drop`.
- `replace(&mut x, y)` puts `y` in the place of `x` and gives the old value.
- References cannot be kept on the heap.
- A program that runs out of memory ends with exit code 71. The proofs do not rule that out.

A type may contain itself inside of a `Box` or a `Vec`. `height(x)` is more than the height
of everything inside of `x`, so recursion over such a value ends:

```rust
enum List { Empty, More(Box<Node>) }
struct Node { value: u32, next: List }

spec fn length(l: List) -> int decreases { height(l) } {
    match l { Empty => 0, More(n) => 1 + length(n.next) }
}

#[total]
fn free(l: List) -> u64
    requires { length(l) <= 1000 }
    ensures { result == length(l) }
    decreases { height(l) }
{
    match l {
        List::Empty => 0,
        List::More(b) => {
            let Node { value, next } = *b;
            free(next) + 1
        }
    }
}
```

## References in values

Structs, enums and arrays may hold shared references. Such a value borrows what they lead
to, and in contracts a reference is what it leads to, as everywhere else.

```rust
struct Line { text: &[u8], start: usize }
impl Copy for Line {}

#[total]
fn first(l: Line) -> u8
    requires { l.start < len(l.text) }
    ensures { result == l.text[l.start] }
{
    l.text[l.start]
}
```

Whoever has a `&mut Line` may change `start`, but not `text`: the owner would not know
what the value borrows from then on.

## Helping the prover

`spec fn` defines something to talk about, `lemma` proves something about it, and a
`proof` block uses it in code. Lemmas may be recursive, which is proof by induction.

```rust
spec fn sum_to(n: int) -> int decreases { n } {
    if n <= 0 { 0 } else { n + sum_to(n - 1) }
}

lemma formula(n: int)
    requires { 0 <= n }
    ensures { sum_to(n) * 2 == n * (n + 1) }
    decreases { n }
{
    if n > 0 {
        formula(n - 1);
    }
}

#[total]
fn sum(n: u32) -> u64
    requires { n <= 1000 }
    ensures { result * 2 == n * (n + 1) }
{
    let mut out = 0u64;
    for i in 0..n
        invariant { out == sum_to(i), i <= n, out <= i * 1000 }
    {
        out += (i as u64) + 1;
    }
    proof { formula(n); }
    out
}
```

`assert { .. }` proves something on the way and `assert { .. } by { .. }` gives it a proof
of its own. How long the prover looks is counted in steps, so a proof that is found once is
found on every computer. When a goal fails, `wyo check --explain` shows what was known.
