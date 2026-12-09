# The Sandwich Theorem in Lean 4

[![Build](https://github.com/satyapratheektata/lean-sandwich-demo/actions/workflows/build.yml/badge.svg)](https://github.com/satyapratheektata/lean-sandwich-demo/actions/workflows/build.yml)
[![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue)](https://lean-lang.org)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

One theorem, proved twice in [Lean 4](https://lean-lang.org):

1. **From scratch**, with no imports at all. We build our own natural numbers, our own order, and our own definition of convergence, and then prove the theorem with **zero axioms**.
2. **With [Mathlib](https://github.com/leanprover-community/mathlib4)**, where the same theorem for real sequences is **one line**, because Mathlib has already proved it.

These are the live-demo files for the talk *Lean: from claims to checked truth*.

## Open in your browser (nothing to install)

| Demo | Open live | Scan |
|---|---|---|
| **A. From scratch** (no imports, no axioms) | [▶ Open in the Lean playground](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Fsatyapratheektata%2Flean-sandwich-demo%2Fmain%2FDemo%2FSandwichFromScratch.lean) | <img src="assets/qr-from-scratch.svg" width="140" alt="QR code: demo A in the Lean playground"> |
| **B. With Mathlib** (real numbers, one-line proof) | [▶ Open in the Lean playground](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Fsatyapratheektata%2Flean-sandwich-demo%2Fmain%2FDemo%2FSandwichMathlib.lean) | <img src="assets/qr-mathlib.svg" width="140" alt="QR code: demo B in the Lean playground"> |

The playground at [live.lean-lang.org](https://live.lean-lang.org) is the official one, run by the Lean community. Click any line of a proof and the panel on the right shows the goal at that point. Mathlib takes a few seconds to load the first time.

## The theorem

If three sequences satisfy $a_n \le b_n \le c_n$ for every $n$, and $a_n \to L$ and $c_n \to L$, then $b_n \to L$.

**A. From scratch** (`Demo/SandwichFromScratch.lean`)
- Defines `N` (natural numbers as `zero` / `succ`), `N.add` and `N.Le` by hand.
- States only the two order laws the proof needs, as a `NumberSystem` class, so the theorem holds in *any* system satisfying them.
- Defines `Converges a L` with the usual ε–T definition.
- Proves `sandwich` in 9 tactic steps, each with a plain-English comment.
- `#print axioms sandwich` reports: **does not depend on any axioms**.

**B. With Mathlib** (`Demo/SandwichMathlib.lean`)
- States the theorem for `ℕ → ℝ` using Mathlib's `Tendsto … atTop (𝓝 L)`.
- Proof: `tendsto_of_tendsto_of_tendsto_of_le_of_le ha hc hab hbc`.
- Example: (−1)ⁿ/(n+1) → 0, squeezed between ±1/(n+1).
- `#print axioms sandwich_real` reports Lean's three standard axioms: `propext`, `Classical.choice`, `Quot.sound`.
- Try it: replace the proof with `by exact?` and Lean searches Mathlib and finds the lemma on its own.

**Why two versions?** A proof is evidence *relative to its axioms*. Version A needs none; version B inherits the classical axioms that Mathlib's real numbers are built on. `#print axioms` shows you exactly which.

## Build locally

You need [Lean 4 via elan](https://lean-lang.org/install/).

```bash
git clone https://github.com/satyapratheektata/lean-sandwich-demo
cd lean-sandwich-demo
lake exe cache get   # download prebuilt Mathlib (saves a long build)
lake build
```

The toolchain is pinned to Lean `v4.36.0` with the matching Mathlib release (`lean-toolchain`, `lakefile.toml`). Every push is checked by GitHub Actions.

## Repository layout

```
Demo/
  SandwichFromScratch.lean   # A: no imports, zero axioms
  SandwichMathlib.lean       # B: Mathlib, one-line proof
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
