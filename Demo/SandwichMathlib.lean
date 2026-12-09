module

import Mathlib

/-!
# The Sandwich (Squeeze) Theorem, with Mathlib

The same idea as the from-scratch file, now for real sequences ℕ → ℝ, using
Mathlib's real numbers, limits (`Tendsto`) and neighbourhoods (`𝓝 L`).
The file follows the order of a mathematics text:

  1. Definitions     three concrete sequences
  2. Proposition     the Sandwich Theorem for real sequences (one line)
  3. Lemmas          bounds and limits for our three sequences
  4. Theorem         (−1)ⁿ/(n+1) → 0

To Lean's kernel, `proposition`, `lemma` and `theorem` are the same kind of
object (a theorem); the word only signals weight to the human reader.
Mathlib already provides `lemma`. We add `proposition` the same way.
-/

/-- `proposition` is a synonym for `theorem`. -/
macro mods:declModifiers "proposition " id:declId sig:declSig val:declVal : command =>
  `($mods:declModifiers theorem $id:declId $sig:declSig $val:declVal)

open Filter Topology

/-! # 1. Definitions -/

/-- The lower sequence: −1/(n+1). -/
noncomputable def lower (n : ℕ) : ℝ := -(1 / (n + 1))

/-- The sequence we care about: (−1)ⁿ/(n+1), which flips sign every step. -/
noncomputable def wiggle (n : ℕ) : ℝ := (-1) ^ n / (n + 1)

/-- The upper sequence: 1/(n+1). -/
noncomputable def upper (n : ℕ) : ℝ := 1 / (n + 1)

/-! # 2. Proposition: the Sandwich Theorem for real sequences

The whole proof is one line, because Mathlib has already proved it.
Live-demo moment: delete the proof line and type `exact?` instead.
Lean searches Mathlib and suggests the lemma itself. -/

proposition sandwich_real (a b c : ℕ → ℝ) (L : ℝ)
    (hab : ∀ n, a n ≤ b n) (hbc : ∀ n, b n ≤ c n)
    (ha : Tendsto a atTop (𝓝 L)) (hc : Tendsto c atTop (𝓝 L)) :
    Tendsto b atTop (𝓝 L) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le ha hc hab hbc

/-! # 3. Lemmas -/

/-- The upper sequence tends to 0 (a standard Mathlib fact). -/
lemma upper_tendsto : Tendsto upper atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The lower sequence is the negative of the upper one, so it tends to −0 = 0. -/
lemma lower_tendsto : Tendsto lower atTop (𝓝 0) := by
  simpa [lower, upper] using upper_tendsto.neg

/-- lower ≤ wiggle, for every n. -/
lemma lower_le_wiggle (n : ℕ) : lower n ≤ wiggle n := by
  have hpos : (0 : ℝ) < n + 1 := by positivity
  rw [lower, wiggle, neg_div', div_le_div_iff_of_pos_right hpos]
  rcases neg_one_pow_eq_or ℝ n with h | h <;> norm_num [h]

/-- wiggle ≤ upper, for every n. -/
lemma wiggle_le_upper (n : ℕ) : wiggle n ≤ upper n := by
  have hpos : (0 : ℝ) < n + 1 := by positivity
  rw [wiggle, upper, div_le_div_iff_of_pos_right hpos]
  rcases neg_one_pow_eq_or ℝ n with h | h <;> norm_num [h]

/-! # 4. Theorem -/

/-- (−1)ⁿ/(n+1) → 0: it is squeezed between −1/(n+1) and 1/(n+1). -/
theorem wiggle_tendsto_zero : Tendsto wiggle atTop (𝓝 0) :=
  sandwich_real lower wiggle upper 0 lower_le_wiggle wiggle_le_upper lower_tendsto upper_tendsto

-- Which axioms did the final result use?
-- (Expect Lean's three standard ones, inherited from Mathlib's real numbers.)
#print axioms wiggle_tendsto_zero
