/-!
# Robinson arithmetic does not decide whether `x + y = y + x`

Robinson arithmetic `Q` has zero, successor, addition and multiplication, and seven axioms. It
has no induction. Every true statement about specific numerals, such as `2 + 3 = 3 + 2`, is
provable in `Q`; the general law `x + y = y + x` is not. The natural numbers satisfy the axioms
and the law. Add two elements `p` and `q` that are their own successors, and the axioms still
hold while `p + q ≠ q + p`. Peano arithmetic is `Q` plus induction, and induction is exactly
what proves commutativity there.

**Reading the notation.** `Nat` is the natural numbers `0, 1, 2, …`; `A → B` is a function, or
"if `A` then `B`"; `∀`, `∃`, `¬`, `≠` read "for every", "there is", "not", "is not equal to".
`match` defines a function case by case. In proofs, `cases` splits an object into the forms it
can take, `simp` simplifies with the definitions given, `omega` settles linear facts about
`Nat`, `decide` evaluates a closed statement, and `<;>` applies a step to every case.
-/

/-- `proposition` and `lemma` are synonyms for `theorem`: the kernel stores all three as the same
kind of object, and the word tells the reader its weight. Mathlib supplies `lemma`; nothing is
imported here, so both are written out. -/
macro mods:declModifiers "proposition " id:declId sig:declSig val:declVal : command =>
  `($mods:declModifiers theorem $id:declId $sig:declSig $val:declVal)

/-- See `proposition`. -/
macro mods:declModifiers "lemma " id:declId sig:declSig val:declVal : command =>
  `($mods:declModifiers theorem $id:declId $sig:declSig $val:declVal)

/-! ## Definitions -/

/-- The seven axioms of Robinson arithmetic, for a zero `z`, successor `s`, addition `add`
and multiplication `mul`. -/
structure IsRobinsonQ {M : Type} (z : M) (s : M → M) (add mul : M → M → M) : Prop where
  succ_ne_zero : ∀ x, s x ≠ z
  succ_inj : ∀ x y, s x = s y → x = y
  zero_or_succ : ∀ x, x ≠ z → ∃ y, x = s y
  add_zero : ∀ x, add x z = x
  add_succ : ∀ x y, add x (s y) = s (add x y)
  mul_zero : ∀ x, mul x z = z
  mul_succ : ∀ x y, mul x (s y) = add (mul x y) x

/-- The statement in question: addition is commutative. -/
def AddComm {M : Type} (add : M → M → M) : Prop :=
  ∀ x y, add x y = add y x

/-- The natural numbers, plus two extra elements `p` and `q`. -/
inductive M where
  | nat : Nat → M
  | p : M
  | q : M
  deriving DecidableEq

namespace M

/-- Successor: `n ↦ n + 1` on numbers; `p` and `q` are their own successors. -/
def s : M → M
  | nat n => nat (n + 1)
  | p => p
  | q => q

/-- Addition: ordinary on numbers; adding a number to `p` or `q` leaves it unchanged; adding
`p` gives `p` and adding `q` gives `q`, whatever is on the left. -/
def add : M → M → M
  | nat m, nat n => nat (m + n)
  | p, nat _ => p
  | q, nat _ => q
  | _, p => p
  | _, q => q

/-- Multiplication: ordinary on numbers; `p · (n + 1) = p` and `q · (n + 1) = q`; anything
times `p` or `q` is `p`, except that `q` times either is `q`. -/
def mul : M → M → M
  | nat m, nat n => nat (m * n)
  | p, nat 0 => nat 0
  | p, nat (_ + 1) => p
  | q, nat 0 => nat 0
  | q, nat (_ + 1) => q
  | q, p => q
  | q, q => q
  | _, p => p
  | _, q => p

end M

/-! ## Propositions -/

/-- In the extended model, `p + q = q` while `q + p = p`. -/
proposition M_not_addComm : ¬ AddComm M.add :=
  fun h => absurd (h M.p M.q) (by decide)

/-- In the natural numbers, addition is commutative. -/
proposition nat_addComm : AddComm Nat.add :=
  Nat.add_comm

/-! ## Lemmas -/

/-- The extended model satisfies the seven axioms. Each axiom is checked case by case on the
forms `nat n`, `p`, `q` of its variables. -/
lemma M_isRobinsonQ : IsRobinsonQ (M.nat 0) M.s M.add M.mul where
  succ_ne_zero x := by cases x <;> simp [M.s]
  succ_inj x y h := by cases x <;> cases y <;> simp_all [M.s]
  zero_or_succ x hx := by
    match x with
    | .nat 0 => exact absurd rfl hx
    | .nat (n + 1) => exact ⟨.nat n, rfl⟩
    | .p => exact ⟨.p, rfl⟩
    | .q => exact ⟨.q, rfl⟩
  add_zero x := by cases x <;> rfl
  add_succ x y := by cases x <;> cases y <;> rfl
  mul_zero x := by cases x <;> rfl
  mul_succ x y := by
    cases x <;> cases y
    all_goals first | rfl | (rename_i n; cases n <;> rfl)

/-- The natural numbers satisfy the seven axioms. -/
lemma nat_isRobinsonQ : IsRobinsonQ 0 Nat.succ Nat.add Nat.mul where
  succ_ne_zero x := Nat.succ_ne_zero x
  succ_inj _ _ h := Nat.succ.inj h
  zero_or_succ x hx := ⟨x - 1, by omega⟩
  add_zero _ := rfl
  add_succ _ _ := rfl
  mul_zero _ := rfl
  mul_succ _ _ := rfl

/-! ## Theorem -/

/-- **Commutativity of addition is independent of Robinson arithmetic.** It fails in the
extended model and holds in the natural numbers, so the axioms of `Q` neither prove nor refute
it. -/
theorem addComm_independent :
    (¬ ∀ (M : Type) (z : M) (s : M → M) (add mul : M → M → M),
        IsRobinsonQ z s add mul → AddComm add) ∧
    (¬ ∀ (M : Type) (z : M) (s : M → M) (add mul : M → M → M),
        IsRobinsonQ z s add mul → ¬ AddComm add) :=
  ⟨fun h => M_not_addComm (h _ _ _ _ _ M_isRobinsonQ),
   fun h => h _ _ _ _ _ nat_isRobinsonQ nat_addComm⟩

#print axioms addComm_independent
