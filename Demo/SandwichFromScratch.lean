/-!
# The Sandwich (Squeeze) Theorem, built from scratch

No `import`, no Mathlib, no real numbers.
We define everything we use ourselves, and lay the file out the way a
mathematics text is laid out:

  0. Vocabulary      what the kernel distinguishes, and what it doesn't
  1. Definitions     natural numbers, order, a "number system", convergence
  2. Propositions    general facts about our order on the natural numbers
  3. Lemmas          the two small facts the final proof leans on
  4. Theorem         the Sandwich Theorem itself
-/

/-! ## 0. Vocabulary: what Lean's kernel actually distinguishes

The kernel stores two different kinds of object here:
* **definitions** (`inductive`, `def`, `class`): data and meanings. The kernel can
  unfold them, and they can be computed with.
* **theorems**: proofs. By proof irrelevance the kernel never needs to look inside
  them again; only *that* the statement is proved matters.

"Proposition", "lemma" and "theorem" are **not** different to the kernel. All
three produce exactly the same kind of object (a theorem); the word only tells
the human reader how much weight a result carries. Mathlib provides `lemma` as
a synonym for `theorem`. We import nothing, so we define `proposition` and
`lemma` ourselves, as plain synonyms. (Check: `#print N.le_trans` reports
`theorem N.le_trans`.) -/

/-- `proposition` is a synonym for `theorem`. -/
macro mods:declModifiers "proposition " id:declId sig:declSig val:declVal : command =>
  `($mods:declModifiers theorem $id:declId $sig:declSig $val:declVal)

/-- `lemma` is a synonym for `theorem`. -/
macro mods:declModifiers "lemma " id:declId sig:declSig val:declVal : command =>
  `($mods:declModifiers theorem $id:declId $sig:declSig $val:declVal)

/-! # 1. Definitions -/

/-! ### 1a. Natural numbers, from nothing -/

/-- A natural number is either `zero` or the `succ`essor of a natural number. -/
inductive N where
  | zero : N
  | succ : N → N

namespace N

/-- Addition, defined by recursion on the second argument. -/
def add : N → N → N
  | n, zero   => n
  | n, succ m => succ (add n m)

/-- `Le a b` ("a ≤ b"): either `b` is `a`, or `b` is a successor of something above `a`. -/
inductive Le : N → N → Prop where
  | refl (n : N)                 : Le n n
  | step {n m : N} : Le n m → Le n (succ m)

end N

/-! ### 1b. A "number system": only the laws the proof needs

We do NOT say what the numbers are (reals, rationals, …).
We only list the operations and the two laws our proof will use.
Any system obeying these laws inherits the theorem. -/

class NumberSystem (α : Type) where
  zero : α
  add  : α → α → α
  sub  : α → α → α
  lt   : α → α → Prop          -- "<"
  le   : α → α → Prop          -- "≤"
  /-- if a < b and b ≤ c then a < c -/
  lt_of_lt_of_le : ∀ {a b c : α}, lt a b → le b c → lt a c
  /-- if a ≤ b and b < c then a < c -/
  lt_of_le_of_lt : ∀ {a b c : α}, le a b → lt b c → lt a c

open NumberSystem

/-! ### 1c. What "the sequence `a` converges to `L`" means

For every tolerance ε > 0 there is a time N after which
every term a(n) lies strictly between L − ε and L + ε. -/

def Converges {α : Type} [NumberSystem α] (a : N → α) (L : α) : Prop :=
  ∀ ε : α, lt zero ε →
    ∃ T : N, ∀ n : N, N.Le T n →
      lt (sub L ε) (a n) ∧ lt (a n) (add L ε)

/-! # 2. Propositions

General facts about our order `≤` on `N`: it is transitive, `0` is below
everything, and adding one to both sides preserves it. -/

namespace N

/-- If `a ≤ b` and `b ≤ c` then `a ≤ c`. -/
proposition le_trans {a b c : N} (h₁ : Le a b) (h₂ : Le b c) : Le a c := by
  induction h₂ with
  | refl => exact h₁
  | step _ ih => exact Le.step ih

/-- `0 ≤ n` for every `n`. -/
proposition zero_le (n : N) : Le zero n := by
  induction n with
  | zero => exact Le.refl zero
  | succ n ih => exact Le.step ih

/-- If `a ≤ b` then `a + 1 ≤ b + 1`. -/
proposition succ_le_succ {a b : N} (h : Le a b) : Le (succ a) (succ b) := by
  induction h with
  | refl => exact Le.refl _
  | step _ ih => exact Le.step ih

/-! # 3. Lemmas

The final proof waits until a time after *both* `T₁` and `T₂`.
These two lemmas say that `T₁ + T₂` is such a time. -/

/-- `a ≤ a + b` -/
lemma le_add_right (a b : N) : Le a (add a b) := by
  induction b with
  | zero => exact Le.refl a
  | succ b ih => exact Le.step ih

/-- `b ≤ a + b` -/
lemma le_add_left (a b : N) : Le b (add a b) := by
  induction b with
  | zero => exact zero_le a
  | succ b ih => exact succ_le_succ ih

end N

/-! # 4. Theorem: the Sandwich Theorem

If a(n) ≤ b(n) ≤ c(n) for every n,
and both a and c converge to L,
then b converges to L too. -/

theorem sandwich {α : Type} [NumberSystem α]
    (a b c : N → α) (L : α)
    (hab : ∀ n, le (a n) (b n))       -- a is below b
    (hbc : ∀ n, le (b n) (c n))       -- b is below c
    (ha : Converges a L)              -- a → L
    (hc : Converges c L) :            -- c → L
    Converges b L := by               -- goal: b → L
  intro ε hε                          -- take any tolerance ε > 0
  obtain ⟨T₁, h₁⟩ := ha ε hε          -- after time T₁, a is within ε of L
  obtain ⟨T₂, h₂⟩ := hc ε hε          -- after time T₂, c is within ε of L
  refine ⟨N.add T₁ T₂, ?_⟩            -- choose the later time T₁ + T₂
  intro n hn                          -- take any n after T₁ + T₂
  have hn₁ : N.Le T₁ n := N.le_trans (N.le_add_right T₁ T₂) hn   -- so n is after T₁
  have hn₂ : N.Le T₂ n := N.le_trans (N.le_add_left T₁ T₂) hn    -- and n is after T₂
  constructor
  · -- lower side:  L − ε < a n ≤ b n
    exact lt_of_lt_of_le (h₁ n hn₁).1 (hab n)
  · -- upper side:  b n ≤ c n < L + ε
    exact lt_of_le_of_lt (hbc n) (h₂ n hn₂).2

-- Which axioms did the proof use? (Expect: none at all.)
#print axioms sandwich
