module

public import Mathlib

/-!
# The Sandwich (Squeeze) Theorem, with Mathlib

The same theorem as the from-scratch file, now for real sequences ℕ → ℝ,
using Mathlib's real numbers, absolute value and limits.
The file follows the order of a mathematics text:

  0. Glossary        every keyword, symbol and tactic used below
  1. Definition      what "a converges to L" means, via Mathlib's limits
  2. Proposition     that definition is the familiar ε–T definition
  3. Lemmas          eventually b is above L − ε; eventually b is below L + ε
  4. Theorem         the Sandwich Theorem
  Remark             Mathlib already knows the theorem: a one-line proof
-/

/-! ## 0. Glossary (a *pratipadārtham*: the meaning of every word used)

**File structure**
* `module` — this file uses Lean's module system, which Mathlib is built for.
  In a module, declarations are private to the file unless marked public.
* `public import Mathlib` — load the whole Mathlib library, and let our public
  declarations mention its types (such as `ℝ`).
* `@[expose] public section` … `end` — everything in between is public, with its
  definitions visible to other files.
* `open Filter Topology` — use the short names `Tendsto`, `atTop`, `𝓝` instead of
  `Filter.Tendsto`, `Filter.atTop`, `nhds`.
* `macro … => …` — teach Lean a new word by rewriting it into existing syntax
  (used once, to make `proposition` mean `theorem`).
* `/-! … -/`, `/-- … -/`, `-- …` — section text, documentation attached to the
  next declaration, and a comment. None of them affect the mathematics.

**Kinds of declaration**
* `def` — a **definition**: gives a name to a meaning. The kernel can unfold it.
* `proposition`, `lemma`, `theorem` — a **proved statement**. All three are the
  same kind of object to the kernel; the word only signals weight to the reader.
  (`lemma` comes from Mathlib; `proposition` is defined below.)
* `example` — a proof that Lean checks but does not store under a name.
* `#print axioms X` — ask Lean which axioms the proof of `X` ultimately relies on.

**Types and symbols**
* `ℕ` — natural numbers 0, 1, 2, …   `ℝ` — real numbers (Mathlib's construction).
* `a : ℕ → ℝ` — "a is a function from ℕ to ℝ": a real sequence a(0), a(1), …
  `a n` — the n-th term, a(n).
* `Prop` — the type of statements (things that can be proved or refuted).
* `x : T` — "x has type T". `(h : P)` — a hypothesis named `h` saying `P`.
  `{x : T}` — an argument that Lean fills in by itself.
* `∀ x, P x` — for every x.  `∃ x, P x` — there exists x.
  `∀ ε > 0, P ε` — for every ε with ε > 0.  `∀ n ≥ T, P n` — for every n with n ≥ T.
* `↔` — if and only if.  `∧` — and.  `≤ < ≥` — the usual orders on ℝ and ℕ.
* `|x|` — absolute value.  `max T₁ T₂` — the larger of the two numbers.
* `Tendsto a atTop (𝓝 L)` — Mathlib's "a(n) → L as n → ∞": as n grows (`atTop`),
  a(n) ends up inside every neighbourhood of L (`𝓝 L`).

**Mathlib facts used** (each already proved in Mathlib)
* `Metric.tendsto_atTop` — `Tendsto a atTop (𝓝 L)` ↔ ∀ ε > 0, ∃ T, ∀ n ≥ T, dist (a n) L < ε.
* `Real.dist_eq` — on ℝ, `dist x y = |x − y|`.
* `abs_lt` — `|x| < ε` ↔ `−ε < x ∧ x < ε`.
* `le_of_max_le_left`, `le_of_max_le_right` — if `max T₁ T₂ ≤ n` then `T₁ ≤ n`, and `T₂ ≤ n`.
* `tendsto_of_tendsto_of_tendsto_of_le_of_le` — Mathlib's own Sandwich Theorem.

**Proof steps (tactics)**
* `:= by …` — the proof follows, built from tactics. `:= …` without `by` gives the proof directly.
* `simp only [facts]` — rewrite the goal using exactly the listed facts.
* `rw [fact]` — replace the left side of an equation or `↔` by its right side.
* `intro x hx` — to prove "for every x, if … then …", take an arbitrary `x` and its hypothesis `hx`.
* `obtain ⟨T, hT⟩ := h` — `h` says "there exists T with …": name that T and its property `hT`.
* `refine ⟨T, fun n hn => ?_⟩` — prove "∃ T, ∀ n ≥ T, …" by choosing this `T`, taking any `n`
  with `hn : n ≥ T`, and leaving what remains (`?_`) as the next goal.
* `have h := …` — record an intermediate fact under the name `h`.
* `h.1`, `h.2` — the first and second part of `h` (the two sides of an `∧`,
  or the two directions of an `↔`).
* `constructor` — split a goal `P ∧ Q` into two goals, `P` and `Q`.
* `·` — begin the proof of one of those goals.
* `linarith [facts]` — close a goal that follows from the hypotheses and the listed facts
  by adding and scaling linear inequalities.
* `exact?` — search Mathlib for a fact that closes the goal (used only in the live demo).
-/

/-- `proposition` is a synonym for `theorem`. -/
macro mods:declModifiers "proposition " id:declId sig:declSig val:declVal : command =>
  `($mods:declModifiers theorem $id:declId $sig:declSig $val:declVal)

@[expose] public section

open Filter Topology

/-! # 1. Definition -/

/-- `ConvergesTo a L`: the sequence `a` tends to `L`, in Mathlib's sense. -/
def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  Tendsto a atTop (𝓝 L)

/-! # 2. Proposition

Mathlib's definition says exactly what the textbook ε–T definition says. -/

/-- `a → L` iff for every ε > 0 there is a time T after which |a(n) − L| < ε. -/
proposition convergesTo_iff (a : ℕ → ℝ) (L : ℝ) :
    ConvergesTo a L ↔ ∀ ε > 0, ∃ T : ℕ, ∀ n ≥ T, |a n - L| < ε := by
  simp only [ConvergesTo, Metric.tendsto_atTop, Real.dist_eq]

/-! # 3. Lemmas

The two halves of the squeeze, one for each side. -/

/-- If `a ≤ b` and `a → L`, then eventually `b` is above `L − ε`. -/
lemma eventually_above {a b : ℕ → ℝ} {L ε : ℝ}
    (hab : ∀ n, a n ≤ b n) (ha : ConvergesTo a L) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ n ≥ T, L - ε < b n := by
  obtain ⟨T, hT⟩ := (convergesTo_iff a L).1 ha ε hε   -- after T, a is within ε of L
  refine ⟨T, fun n hn => ?_⟩
  have h := (abs_lt.1 (hT n hn)).1                     -- −ε < a n − L
  linarith [hab n]                                     -- and a n ≤ b n

/-- If `b ≤ c` and `c → L`, then eventually `b` is below `L + ε`. -/
lemma eventually_below {b c : ℕ → ℝ} {L ε : ℝ}
    (hbc : ∀ n, b n ≤ c n) (hc : ConvergesTo c L) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ n ≥ T, b n < L + ε := by
  obtain ⟨T, hT⟩ := (convergesTo_iff c L).1 hc ε hε   -- after T, c is within ε of L
  refine ⟨T, fun n hn => ?_⟩
  have h := (abs_lt.1 (hT n hn)).2                     -- c n − L < ε
  linarith [hbc n]                                     -- and b n ≤ c n

/-! # 4. Theorem: the Sandwich Theorem

If a(n) ≤ b(n) ≤ c(n) for every n, and both a and c converge to L,
then b converges to L too. -/

theorem sandwich (a b c : ℕ → ℝ) (L : ℝ)
    (hab : ∀ n, a n ≤ b n)            -- a is below b
    (hbc : ∀ n, b n ≤ c n)            -- b is below c
    (ha : ConvergesTo a L)            -- a → L
    (hc : ConvergesTo c L) :          -- c → L
    ConvergesTo b L := by             -- goal: b → L
  rw [convergesTo_iff]                -- switch to the ε–T form
  intro ε hε                          -- take any tolerance ε > 0
  obtain ⟨T₁, h₁⟩ := eventually_above hab ha hε   -- after T₁, b > L − ε
  obtain ⟨T₂, h₂⟩ := eventually_below hbc hc hε   -- after T₂, b < L + ε
  refine ⟨max T₁ T₂, fun n hn => ?_⟩               -- wait until after both
  rw [abs_lt]                                      -- |b n − L| < ε: two inequalities
  constructor
  · linarith [h₁ n (le_of_max_le_left hn)]         -- lower side
  · linarith [h₂ n (le_of_max_le_right hn)]        -- upper side

/-! # Remark: Mathlib already knows this

The same theorem, stated directly with `Tendsto`, has a one-line proof, because
Mathlib proved it long ago. Live-demo moment: delete the proof line and type
`exact?` in its place. -/

example (a b c : ℕ → ℝ) (L : ℝ)
    (hab : ∀ n, a n ≤ b n) (hbc : ∀ n, b n ≤ c n)
    (ha : Tendsto a atTop (𝓝 L)) (hc : Tendsto c atTop (𝓝 L)) :
    Tendsto b atTop (𝓝 L) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le ha hc hab hbc

end

-- Which axioms did the theorem use?
-- (Expect Lean's three standard ones, inherited from Mathlib's real numbers.)
#print axioms sandwich
