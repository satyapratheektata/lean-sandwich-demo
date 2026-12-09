/-!
# The Sandwich (Squeeze) Theorem, built from scratch

No `import`, no Mathlib, no real numbers.
We define everything we use ourselves, and lay the file out the way a
mathematics text is laid out:

  0. Glossary        every keyword, symbol and tactic used below
  1. Definitions     natural numbers, order, a "number system", convergence
  2. Propositions    general facts about our order on the natural numbers
  3. Lemmas          the two small facts the final proof leans on
  4. Theorem         the Sandwich Theorem itself
-/

/-! ## 0. Glossary (a *pratipadārtham*: the meaning of every word used)

Nothing is imported, so every word below is either part of Lean itself or
defined in this file.

**What Lean's kernel distinguishes**
* **Definitions** (`inductive`, `def`, `class`): data and meanings. The kernel can
  unfold them, and they can be computed with.
* **Theorems**: proofs. By proof irrelevance the kernel never looks inside a proof
  again; only *that* the statement is proved matters.
* "Proposition", "lemma" and "theorem" are **not** different to the kernel. All three
  produce the same kind of object (a theorem); the word tells the *reader* how much
  weight a result carries. Mathlib provides `lemma` as a synonym for `theorem`; we
  import nothing, so we define `proposition` and `lemma` ourselves, just below.
  (Check: `#print N.le_trans` reports `theorem N.le_trans`.)

**File structure**
* `/-! … -/`, `/-- … -/`, `-- …` — section text, documentation attached to the next
  declaration, and a comment. None of them affect the mathematics.
* `macro … => …` — teach Lean a new word by rewriting it into existing syntax.
  `declModifiers`, `declId`, `declSig`, `declVal` are the parts of a declaration
  (its modifiers and docstring, its name, its statement, its proof).
* `namespace N` … `end N` — names declared inside get the prefix `N.`
  (so `add` is really `N.add`).
* `open NumberSystem` — use the short names `lt`, `le`, `zero`, … instead of
  `NumberSystem.lt`, `NumberSystem.le`, `NumberSystem.zero`, …
* `#print axioms X` — ask Lean which axioms the proof of `X` ultimately relies on.

**Kinds of declaration**
* `inductive T where | c₁ : … | c₂ : …` — define a new type whose values are built
  only by the listed constructors `c₁`, `c₂`, …
* `def f : A → B | pattern => value …` — define a function case by case
  (pattern matching), here by recursion.
* `class C (α : Type) where field : …` — a **structure on a type**: a list of operations
  and laws. The laws are **assumptions** (hypotheses), not things we prove.
* `proposition`, `lemma`, `theorem` — proved statements (see above).

**Types and symbols**
* `Type` — the type of types (`N`, or any number system `α`).
* `Prop` — the type of statements (things that can be proved or refuted).
* `x : T` — "x has type T". `(h : P)` — a hypothesis named `h` saying `P`.
  `{x : T}` — an argument that Lean fills in by itself.
  `[NumberSystem α]` — "α comes with a `NumberSystem` structure", found automatically.
* `A → B` — functions from A to B; between statements, "if A then B".
  `a : N → α` is a sequence a(0), a(1), …, and `a n` is its n-th term.
* `∀ x, P x` — for every x.  `∃ x, P x` — there exists x.  `∧` — and.
* `α`, `ε`, `T₁`, `h₁`, `hab` — ordinary names; Lean allows Greek letters and subscripts.

**Proof steps (tactics)**
* `:= by …` — the proof follows, built from tactics.
* `induction h with | case => …` — prove a statement for every value (or every proof of
  `Le`) by handling each constructor; `ih` names the induction hypothesis.
* `exact e` — the term `e` proves the goal exactly.
* `_` — "Lean, work this part out yourself."
* `intro x hx` — to prove "for every x, if … then …", take an arbitrary `x` and its hypothesis `hx`.
* `obtain ⟨T, hT⟩ := h` — `h` says "there exists T with …": name that T and its property `hT`.
* `refine ⟨T, ?_⟩` — prove "∃ T, …" by choosing this `T`, leaving the rest (`?_`) as the next goal.
* `have h : P := e` — record the intermediate fact `P`, proved by `e`, under the name `h`.
* `h.1`, `h.2` — the left and right halves of an `∧`.
* `constructor` — split a goal `P ∧ Q` into two goals, `P` and `Q`.
* `·` — begin the proof of one of those goals.
-/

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

For every tolerance ε > 0 there is a time T after which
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
