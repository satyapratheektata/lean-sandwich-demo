/-!
# The Sandwich (Squeeze) Theorem, built from scratch

No `import`, no Mathlib, no real numbers.
We define everything we use ourselves:
  1. our own natural numbers   (the "time" index n = 0, 1, 2, ...)
  2. our own "number system"   (only the laws the proof actually needs)
  3. what "a sequence converges to L" means
  4. the theorem and its proof
-/

/-! ## 1. Natural numbers, from nothing -/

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

theorem le_trans {a b c : N} (h₁ : Le a b) (h₂ : Le b c) : Le a c := by
  induction h₂ with
  | refl => exact h₁
  | step _ ih => exact Le.step ih

theorem zero_le (n : N) : Le zero n := by
  induction n with
  | zero => exact Le.refl zero
  | succ n ih => exact Le.step ih

theorem succ_le_succ {a b : N} (h : Le a b) : Le (succ a) (succ b) := by
  induction h with
  | refl => exact Le.refl _
  | step _ ih => exact Le.step ih

/-- `a ≤ a + b` -/
theorem le_add_right (a b : N) : Le a (add a b) := by
  induction b with
  | zero => exact Le.refl a
  | succ b ih => exact Le.step ih

/-- `b ≤ a + b` -/
theorem le_add_left (a b : N) : Le b (add a b) := by
  induction b with
  | zero => exact zero_le a
  | succ b ih => exact succ_le_succ ih

end N

/-! ## 2. A "number system": only the laws the proof needs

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

/-! ## 3. What "the sequence `a` converges to `L`" means

For every tolerance ε > 0 there is a time N after which
every term a(n) lies strictly between L − ε and L + ε. -/

def Converges {α : Type} [NumberSystem α] (a : N → α) (L : α) : Prop :=
  ∀ ε : α, lt zero ε →
    ∃ T : N, ∀ n : N, N.Le T n →
      lt (sub L ε) (a n) ∧ lt (a n) (add L ε)

/-! ## 4. The Sandwich Theorem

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
