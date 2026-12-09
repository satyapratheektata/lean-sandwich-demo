module

import Mathlib

/-!
# The Sandwich (Squeeze) Theorem, with Mathlib

Same theorem, now for real sequences ℕ → ℝ, using Mathlib's
definitions of ℝ, limits (`Tendsto`), and neighbourhoods (`𝓝 L`).
-/

open Filter Topology

-- The whole proof is one line: Mathlib already proved it.
theorem sandwich_real (a b c : ℕ → ℝ) (L : ℝ)
    (hab : ∀ n, a n ≤ b n) (hbc : ∀ n, b n ≤ c n)
    (ha : Tendsto a atTop (𝓝 L)) (hc : Tendsto c atTop (𝓝 L)) :
    Tendsto b atTop (𝓝 L) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le ha hc hab hbc

-- Live-demo moment: delete the line above and type `exact?` instead.
-- Lean searches Mathlib and suggests the lemma itself.

-- A concrete use: (−1)ⁿ/(n+1) → 0, squeezed between −1/(n+1) and 1/(n+1).
example : Tendsto (fun n : ℕ => (-1 : ℝ) ^ n / (n + 1)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hneg : Tendsto (fun n : ℕ => -((1 : ℝ) / (n + 1))) atTop (𝓝 0) := by
    simpa using h.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hneg h (fun n => ?_) (fun n => ?_)
  · have hpos : (0 : ℝ) < n + 1 := by positivity
    rw [neg_div', div_le_div_iff_of_pos_right hpos]
    rcases neg_one_pow_eq_or ℝ n with h | h <;> norm_num [h]
  · have hpos : (0 : ℝ) < n + 1 := by positivity
    rw [div_le_div_iff_of_pos_right hpos]
    rcases neg_one_pow_eq_or ℝ n with h | h <;> norm_num [h]

#print axioms sandwich_real
