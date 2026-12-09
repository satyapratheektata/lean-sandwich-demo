# Lean demos: the Sandwich Theorem, and three statements axioms cannot decide

[![Build](https://github.com/satyapratheektata/lean-sandwich-demo/actions/workflows/build.yml/badge.svg)](https://github.com/satyapratheektata/lean-sandwich-demo/actions/workflows/build.yml)
[![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue)](https://lean-lang.org)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

Live-demo files for the talk *Lean: from claims to checked truth*. Each opens in the official
[Lean playground](https://live.lean-lang.org) with nothing to install; click a line and the panel
on the right shows the goal at that point.

## Proving a theorem

| File | What it proves | Axioms used | Open | Scan |
|---|---|---|---|---|
| [`SandwichFromScratch`](Demo/SandwichFromScratch.lean) | The Sandwich Theorem, with nothing imported: our own natural numbers, order and convergence | none | [▶ playground](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Fsatyapratheektata%2Flean-sandwich-demo%2Fmain%2FDemo%2FSandwichFromScratch.lean) | <img src="assets/qr-from-scratch.svg" width="110" alt="QR code: SandwichFromScratch"> |
| [`SandwichMathlib`](Demo/SandwichMathlib.lean) | The same theorem for real sequences, on Mathlib | `propext`, `Classical.choice`, `Quot.sound` | [▶ playground](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Fsatyapratheektata%2Flean-sandwich-demo%2Fmain%2FDemo%2FSandwichMathlib.lean) | <img src="assets/qr-mathlib.svg" width="110" alt="QR code: SandwichMathlib"> |

The Sandwich Theorem: if `a n ≤ b n ≤ c n` for every `n`, and `a` and `c` both converge to `L`,
then `b` converges to `L`. The from-scratch version assumes only two laws linking `<` and `≤`,
so it holds in any number system that satisfies them, and `#print axioms` reports none. The
Mathlib version inherits Lean's three standard axioms from Mathlib's real numbers. Mathlib also
contains the theorem itself: in the closing remark, replace the proof with `exact?` and Lean
finds it.

## Showing a statement cannot be proved

A statement is unprovable from some axioms when a structure satisfies every axiom and the
statement fails there, since a proof from the axioms would have to work in that structure too.
Each file below builds two structures, one where the statement fails and one where it holds, so
the axioms neither prove nor refute it.

| File | Axioms | Statement | Fails in | Holds in | Open | Scan |
|---|---|---|---|---|---|---|
| [`Groups`](Demo/Unprovable/Groups.lean) | group axioms | `a * b = b * a` | symmetries of a triangle | the one-element group | [▶](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Fsatyapratheektata%2Flean-sandwich-demo%2Fmain%2FDemo%2FUnprovable%2FGroups.lean) | <img src="assets/qr-groups.svg" width="110" alt="QR code: Groups"> |
| [`Geometry`](Demo/Unprovable/Geometry.lean) | incidence axioms of the plane | Playfair's parallel postulate | the 7-point Fano plane | the 4-point plane | [▶](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Fsatyapratheektata%2Flean-sandwich-demo%2Fmain%2FDemo%2FUnprovable%2FGeometry.lean) | <img src="assets/qr-geometry.svg" width="110" alt="QR code: Geometry"> |
| [`RobinsonQ`](Demo/Unprovable/RobinsonQ.lean) | Robinson arithmetic (no induction) | `x + y = y + x` | ℕ with two extra elements | ℕ | [▶](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Fsatyapratheektata%2Flean-sandwich-demo%2Fmain%2FDemo%2FUnprovable%2FRobinsonQ.lean) | <img src="assets/qr-robinson-q.svg" width="110" alt="QR code: RobinsonQ"> |

The geometry file covers incidence only. In full neutral geometry the parallel postulate is
also independent, with the hyperbolic plane as the model where it fails; that model is too
large for a demo. Stronger systems have their own undecided statements (Goodstein's theorem
for Peano arithmetic, the continuum hypothesis for ZFC, its own consistency for Lean), but no
formalization of those runs in the playground.

## How the files are laid out

Every file reads like a mathematics text: a short note on notation, then definitions,
propositions, lemmas, and one theorem. To Lean's kernel only two kinds of object appear here.
`inductive`, `structure`, `class` and `def` make definitions, which the kernel can unfold;
`proposition`, `lemma` and `theorem` all make theorems, stored identically. The word tells the
reader the weight of a result. Mathlib supplies `lemma` as a synonym for `theorem`, and each
file defines the synonyms it needs.

## Build locally

With [Lean 4 via elan](https://lean-lang.org/install/):

```bash
git clone https://github.com/satyapratheektata/lean-sandwich-demo
cd lean-sandwich-demo
lake exe cache get   # prebuilt Mathlib
lake build
```

Lean is pinned to `v4.36.0` with the matching Mathlib. Every push is built by GitHub Actions,
and any warning fails the build.

## Further reading

- [Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/)
- [Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/)
- [Functional Programming in Lean](https://lean-lang.org/functional_programming_in_lean/)
- D. P. Friedman and D. Thrane Christiansen, *The Little Typer* (MIT Press, 2018)

## License

[MIT](LICENSE) © 2026 Satya Pratheek Tata
