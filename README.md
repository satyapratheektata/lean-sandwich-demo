# The Sandwich Theorem in Lean 4

[![Build](https://github.com/satyapratheektata/lean-sandwich-demo/actions/workflows/build.yml/badge.svg)](https://github.com/satyapratheektata/lean-sandwich-demo/actions/workflows/build.yml)
[![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue)](https://lean-lang.org)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

One theorem, proved twice in [Lean 4](https://lean-lang.org):

1. **From scratch**, with no imports at all. We build our own natural numbers, our own order, and our own definition of convergence, and then prove the theorem with **zero axioms**.
2. **With [Mathlib](https://github.com/leanprover-community/mathlib4)**: the same general theorem for real sequences, built on Mathlib's real numbers and limits. Mathlib already knows it too, so it also has a one-line proof.

These are the live-demo files for the talk *Lean: from claims to checked truth*.

## Open in your browser (nothing to install)

| Demo | Open live | Scan |
|---|---|---|
| **A. From scratch** (no imports, no axioms) | [▶ Open in the Lean playground](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Fsatyapratheektata%2Flean-sandwich-demo%2Fmain%2FDemo%2FSandwichFromScratch.lean) | <img src="assets/qr-from-scratch.svg" width="140" alt="QR code: demo A in the Lean playground"> |
| **B. With Mathlib** (real numbers) | [▶ Open in the Lean playground](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Fsatyapratheektata%2Flean-sandwich-demo%2Fmain%2FDemo%2FSandwichMathlib.lean) | <img src="assets/qr-mathlib.svg" width="140" alt="QR code: demo B in the Lean playground"> |

The playground at [live.lean-lang.org](https://live.lean-lang.org) is the official one, run by the Lean community. Click any line of a proof and the panel on the right shows the goal at that point. Mathlib takes a few seconds to load the first time.

## The theorem

If three sequences satisfy $a_n \le b_n \le c_n$ for every $n$, and $a_n \to L$ and $c_n \to L$, then $b_n \to L$.

Both files are laid out like a mathematics text: **definitions → propositions → lemmas → theorem**, with only the final result stated as a `theorem`.

> **What Lean's kernel actually distinguishes.** `inductive`, `def` and `class` create *definitions*: data and meanings that the kernel can unfold and compute with. Everything that is proved is a *theorem* object, and proofs are irrelevant to the kernel once checked. "Proposition", "lemma" and "theorem" are **not** different kernel objects: Mathlib's `lemma` is a synonym for `theorem`, and we define `proposition` the same way. The word tells the *reader* how much weight a result carries.

**A. From scratch** (`Demo/SandwichFromScratch.lean`, no imports)

| Part | What it contains |
|---|---|
| 0. Glossary | Every keyword, symbol and tactic used in the file, explained in plain English; `proposition` and `lemma` defined by hand as synonyms for `theorem` (there is no Mathlib to provide them) |
| 1. Definitions | `N` (natural numbers as `zero` / `succ`), `N.add`, `N.Le`; a `NumberSystem` class whose two order laws are *assumed*, not proved; `Converges a L`, the ε–T definition |
| 2. Propositions | `N.le_trans`, `N.zero_le`, `N.succ_le_succ`: general facts about our order |
| 3. Lemmas | `N.le_add_right`, `N.le_add_left`: `T₁ + T₂` comes after both `T₁` and `T₂` |
| 4. Theorem | `sandwich`, proved in 9 tactic steps with plain-English comments |

`#print axioms sandwich` reports: **does not depend on any axioms**. Because the order laws are assumptions, the theorem holds in *any* number system that satisfies them.

**B. With Mathlib** (`Demo/SandwichMathlib.lean`): the same general theorem, over the real numbers

| Part | What it contains |
|---|---|
| 0. Glossary | Every keyword, symbol, Mathlib fact and tactic used in the file, explained in plain English |
| 1. Definition | `ConvergesTo a L`, defined as Mathlib's `Tendsto a atTop (𝓝 L)` |
| 2. Proposition | `convergesTo_iff`: Mathlib's definition is exactly the ε–T definition (∀ ε > 0, ∃ T, ∀ n ≥ T, \|a n − L\| < ε) |
| 3. Lemmas | `eventually_above` (eventually L − ε < b n) and `eventually_below` (eventually b n < L + ε) |
| 4. Theorem | `sandwich`: if a n ≤ b n ≤ c n for all n, a → L and c → L, then b → L |
| Remark | Stated with `Tendsto`, the same theorem has a **one-line** proof via Mathlib's `tendsto_of_tendsto_of_tendsto_of_le_of_le` (as an `example`, so it adds no new named result) |

`#print axioms sandwich` reports Lean's three standard axioms: `propext`, `Classical.choice`, `Quot.sound`. Try it: in the Remark, replace the proof with `by exact?` and Lean searches Mathlib and finds the lemma on its own.

**Why two versions?** A proof is evidence *relative to its axioms*. Version A needs none; version B inherits the classical axioms that Mathlib's real numbers are built on. `#print axioms` shows you exactly which.

## Build locally

You need [Lean 4 via elan](https://lean-lang.org/install/).

```bash
git clone https://github.com/satyapratheektata/lean-sandwich-demo
cd lean-sandwich-demo
lake exe cache get   # download prebuilt Mathlib (saves a long build)
lake build
```

The toolchain is pinned to Lean `v4.36.0` with the matching Mathlib release (`lean-toolchain`, `lakefile.toml`). Every push is checked by GitHub Actions, with warnings treated as errors.

## Repository layout

```
Demo/
  SandwichFromScratch.lean   # A: no imports, zero axioms
  SandwichMathlib.lean       # B: Mathlib, real sequences
assets/                      # QR codes for the playground links
lakefile.toml                # Lake project (Lean's build tool)
lean-toolchain               # pinned Lean version
```

## Learn more

- [Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/) — the standard introduction to doing maths in Lean
- [Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/)
- [Functional Programming in Lean](https://lean-lang.org/functional_programming_in_lean/)
- *The Little Typer*, D. P. Friedman and D. Thrane Christiansen (MIT Press, 2018) — dependent types, the theory underneath Lean

## License

[MIT](LICENSE) © 2026 Satya Pratheek Tata
