module

public import Mathlib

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

-- In Lean's module system, declarations are private to the file unless made
-- public. We make everything public so names print plainly (and could be imported).
@[expose] public section

open Filter Topology

/-! # 1. Definitions -/

/-- The lower sequence: −1/(n+1). -/
noncomputable def lowerSeq (n : ℕ) : ℝ := -(1 / (n + 1))

/-- The sequence we care about: (−1)ⁿ/(n+1), which flips sign every step. -/
noncomputable def wiggleSeq (n : ℕ) : ℝ := (-1) ^ n / (n + 1)

/-- The upper sequence: 1/(n+1). -/
noncomputable def upperSeq (n : ℕ) : ℝ := 1 / (n + 1)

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
lemma upper_tendsto : Tendsto upperSeq atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The lower sequence is the negative of the upper one, so it tends to −0 = 0. -/
lemma lower_tendsto : Tendsto lowerSeq atTop (𝓝 0) := by
  have h := upper_tendsto.neg   -- −upperSeq → −0
  rw [neg_zero] at h            -- −0 = 0
  exact h                       -- and −upperSeq is lowerSeq, by definition

/-- lowerSeq ≤ wiggleSeq, for every n. -/
lemma lower_le_wiggle (n : ℕ) : lowerSeq n ≤ wiggleSeq n := by
  have hpos : (0 : ℝ) < n + 1 := by positivity
  rw [lowerSeq, wiggleSeq, neg_div', div_le_div_iff_of_pos_right hpos]
  rcases neg_one_pow_eq_or ℝ n with h | h <;> norm_num [h]

/-- wiggleSeq ≤ upperSeq, for every n. -/
lemma wiggle_le_upper (n : ℕ) : wiggleSeq n ≤ upperSeq n := by
  have hpos : (0 : ℝ) < n + 1 := by positivity
  rw [wiggleSeq, upperSeq, div_le_div_iff_of_pos_right hpos]
  rcases neg_one_pow_eq_or ℝ n with h | h <;> norm_num [h]

/-! # 4. Theorem -/

/-- (−1)ⁿ/(n+1) → 0: it is squeezed between −1/(n+1) and 1/(n+1). -/
theorem wiggle_tendsto_zero : Tendsto wiggleSeq atTop (𝓝 0) :=
  sandwich_real lowerSeq wiggleSeq upperSeq 0 lower_le_wiggle wiggle_le_upper lower_tendsto upper_tendsto

end

-- Which axioms did the final result use?
-- (Expect Lean's three standard ones, inherited from Mathlib's real numbers.)
#print axioms wiggle_tendsto_zero
