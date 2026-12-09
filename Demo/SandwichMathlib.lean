module

public import Mathlib

/-!
# The Sandwich Theorem, with Mathlib

The same theorem as `SandwichFromScratch`, now for real sequences `ℕ → ℝ`, on Mathlib's real
numbers, absolute value and limits. The proof uses Lean's three standard axioms, which come
with Mathlib's real numbers. Mathlib already contains the theorem, and the remark at the end
proves it again in one line.

**Reading the notation.** `module`, `public import` and `public section` belong to Lean's
module system: they make Mathlib's declarations, and ours, visible outside this file. `x : T`
says `x` has type `T`; `a : ℕ → ℝ` is a real sequence and `a n` its `n`-th term; `∀ ε > 0` and
`∀ n ≥ T` read "for every `ε > 0`", "for every `n ≥ T`"; `↔` is "if and only if"; `|x|` is the
absolute value. In proofs, `rw` and `simp only` rewrite with the facts listed, `intro` and
`obtain` name objects, `refine` supplies a witness and leaves each `?_` to prove, and
`linarith` closes a goal by adding up linear inequalities.
-/

/-- `proposition` is a synonym for `theorem`, as Mathlib's `lemma` is: the kernel stores all
three as the same kind of object, and the word tells the reader its weight. -/
macro mods:declModifiers "proposition " id:declId sig:declSig val:declVal : command =>
  `($mods:declModifiers theorem $id:declId $sig:declSig $val:declVal)

@[expose] public section

open Filter Topology

/-! ## Definition -/

/-- `a` converges to `L`, in Mathlib's language: `Tendsto a atTop (𝓝 L)` says that as `n`
grows (`atTop`), `a n` ends up inside every neighbourhood of `L` (`𝓝 L`). -/
def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  Tendsto a atTop (𝓝 L)

/-! ## Proposition -/

/-- Mathlib's definition is the ε–T definition: `a → L` iff for every `ε > 0` there is a time
`T` after which `|a n − L| < ε`. Mathlib proves this as `Metric.tendsto_atTop`, with the
distance `dist x y`, which is `|x − y|` on `ℝ` (`Real.dist_eq`). -/
proposition convergesTo_iff (a : ℕ → ℝ) (L : ℝ) :
    ConvergesTo a L ↔ ∀ ε > 0, ∃ T : ℕ, ∀ n ≥ T, |a n - L| < ε := by
  simp only [ConvergesTo, Metric.tendsto_atTop, Real.dist_eq]

/-! ## Lemmas

One for each side of the squeeze. `abs_lt` is Mathlib's `|x| < ε ↔ −ε < x ∧ x < ε`. -/

/-- If `a ≤ b` and `a → L`, then eventually `b n > L − ε`. -/
lemma eventually_above {a b : ℕ → ℝ} {L ε : ℝ}
    (hab : ∀ n, a n ≤ b n) (ha : ConvergesTo a L) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ n ≥ T, L - ε < b n := by
  obtain ⟨T, hT⟩ := (convergesTo_iff a L).1 ha ε hε
  refine ⟨T, fun n hn => ?_⟩
  have h := (abs_lt.1 (hT n hn)).1
  linarith [hab n]

/-- If `b ≤ c` and `c → L`, then eventually `b n < L + ε`. -/
lemma eventually_below {b c : ℕ → ℝ} {L ε : ℝ}
    (hbc : ∀ n, b n ≤ c n) (hc : ConvergesTo c L) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ n ≥ T, b n < L + ε := by
  obtain ⟨T, hT⟩ := (convergesTo_iff c L).1 hc ε hε
  refine ⟨T, fun n hn => ?_⟩
  have h := (abs_lt.1 (hT n hn)).2
  linarith [hbc n]

/-! ## Theorem -/

/-- **The Sandwich Theorem.** If `a n ≤ b n ≤ c n` for every `n`, and `a` and `c` both converge
to `L`, then `b` converges to `L`. After the later of the two times the lemmas give,
`L − ε < b n < L + ε`. -/
theorem sandwich (a b c : ℕ → ℝ) (L : ℝ)
    (hab : ∀ n, a n ≤ b n) (hbc : ∀ n, b n ≤ c n)
    (ha : ConvergesTo a L) (hc : ConvergesTo c L) : ConvergesTo b L := by
  rw [convergesTo_iff]
  intro ε hε
  obtain ⟨T₁, h₁⟩ := eventually_above hab ha hε
  obtain ⟨T₂, h₂⟩ := eventually_below hbc hc hε
  refine ⟨max T₁ T₂, fun n hn => abs_lt.2 ⟨?_, ?_⟩⟩
  · linarith [h₁ n (le_of_max_le_left hn)]
  · linarith [h₂ n (le_of_max_le_right hn)]

/-! ## Remark

Stated with `Tendsto` directly, the theorem is Mathlib's
`tendsto_of_tendsto_of_tendsto_of_le_of_le`. Replace the proof below with `exact?` and Lean
searches Mathlib and finds it. An `example` is checked but not stored under a name. -/

example (a b c : ℕ → ℝ) (L : ℝ) (hab : ∀ n, a n ≤ b n) (hbc : ∀ n, b n ≤ c n)
    (ha : Tendsto a atTop (𝓝 L)) (hc : Tendsto c atTop (𝓝 L)) : Tendsto b atTop (𝓝 L) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le ha hc hab hbc

end

#print axioms sandwich
