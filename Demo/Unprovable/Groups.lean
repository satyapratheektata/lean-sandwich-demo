/-!
# The group axioms do not decide whether `a * b = b * a`

A statement is unprovable from some axioms when a structure satisfies every axiom and the
statement still fails there: a proof from the axioms would have to work in that structure too.
It is unrefutable when another structure satisfies the axioms and the statement. A statement
that is neither is *independent* of the axioms.

Here the axioms are those of a group and the statement is commutativity. The symmetries of a
triangle break it; a group with one element keeps it. Nothing is imported.

**Reading the notation.** `x : T` says `x` has type `T`; `Fin n` is the type of the numbers
`0, …, n − 1`; `A → B` is a function from `A` to `B`, or "if `A` then `B`"; `∀`, `∃`, `¬`, `∧`
read "for every", "there is", "not", "and". `decide` proves a statement about finitely many
cases by checking every case. `⟨x, y, h⟩` packages witnesses with a proof.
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

/-- The group axioms for a multiplication `mul`, an identity `one` and an inverse `inv`. -/
structure IsGroup {G : Type} (mul : G → G → G) (one : G) (inv : G → G) : Prop where
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one

/-- The statement in question: any two elements commute. -/
def Commutative {G : Type} (mul : G → G → G) : Prop :=
  ∀ a b, mul a b = mul b a

/-- The six symmetries of a triangle, numbered `0 = e`, `1 = r`, `2 = r²` (rotations) and
`3 = s`, `4 = sr`, `5 = sr²` (reflections). Row `a`, column `b` of the table is `a * b`. -/
def triangle (a b : Fin 6) : Fin 6 :=
  let table : List (List (Fin 6)) :=
    [[0, 1, 2, 3, 4, 5],
     [1, 2, 0, 5, 3, 4],
     [2, 0, 1, 4, 5, 3],
     [3, 4, 5, 0, 1, 2],
     [4, 5, 3, 2, 0, 1],
     [5, 3, 4, 1, 2, 0]]
  (table.getD a.val []).getD b.val 0

/-- Inverses in the triangle group: each reflection is its own inverse, and `r`, `r²` swap. -/
def triangleInv (a : Fin 6) : Fin 6 :=
  [0, 2, 1, 3, 4, 5].getD a.val 0

/-- The group with one element. -/
def trivialMul (_ _ : Unit) : Unit := ()

/-! ## Propositions -/

/-- In the triangle group, `s * r ≠ r * s`: reflect-then-rotate differs from rotate-then-reflect. -/
proposition triangle_not_commutative : ¬ Commutative triangle :=
  fun h => absurd (h 3 1) (by decide)

/-- In the group with one element, any two elements commute, as there is only one. -/
proposition trivial_commutative : Commutative trivialMul :=
  fun _ _ => rfl

/-! ## Lemmas -/

/-- The triangle table satisfies the group axioms, checked on all 6³ triples. -/
lemma triangle_isGroup : IsGroup triangle 0 triangleInv :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- The group with one element satisfies the group axioms. -/
lemma trivial_isGroup : IsGroup trivialMul () (fun _ => ()) :=
  ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## Theorem -/

/-- **Commutativity is independent of the group axioms.** It holds in some group and fails in
another, so the axioms can neither prove nor refute it. -/
theorem commutativity_independent :
    (¬ ∀ (G : Type) (mul : G → G → G) (one : G) (inv : G → G),
        IsGroup mul one inv → Commutative mul) ∧
    (¬ ∀ (G : Type) (mul : G → G → G) (one : G) (inv : G → G),
        IsGroup mul one inv → ¬ Commutative mul) :=
  ⟨fun h => triangle_not_commutative (h _ triangle 0 triangleInv triangle_isGroup),
   fun h => h _ trivialMul () (fun _ => ()) trivial_isGroup trivial_commutative⟩

#print axioms commutativity_independent
