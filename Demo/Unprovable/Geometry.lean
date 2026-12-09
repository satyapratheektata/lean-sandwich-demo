/-!
# The incidence axioms do not decide the parallel postulate

Euclid's parallel postulate, in Playfair's form: through a point off a line there is a line
that never meets it. The axioms below say only how points and lines meet. The seven-point Fano
plane satisfies them and has no parallel lines at all; the four-point plane satisfies them and
has the parallels Playfair asks for. So these axioms neither prove nor refute the postulate.

This is the incidence part of geometry. In full neutral geometry (with order, congruence and
continuity) the parallel postulate is also independent, with the hyperbolic plane as the model
where it fails; that model is too large to check here.

**Reading the notation.** `Fin n` is the type of the numbers `0, …, n − 1`; `Bool` is
`true`/`false`, and `on P l` used as a statement means `on P l = true`; `∀`, `∃`, `¬`, `∧`, `→`
read "for every", "there is", "not", "and", "if … then". `decide` checks every case of a
statement about finitely many objects.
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

/-- The incidence axioms for an "is on" relation between points and lines. -/
structure IsIncidencePlane {Pt Ln : Type} (on : Pt → Ln → Bool) : Prop where
  line_through : ∀ P Q, P ≠ Q → ∃ l, on P l ∧ on Q l
  line_unique : ∀ P Q l m, P ≠ Q → on P l → on Q l → on P m → on Q m → l = m
  two_points : ∀ l, ∃ P Q, P ≠ Q ∧ on P l ∧ on Q l
  three_points : ∃ P Q R, ∀ l, ¬ (on P l ∧ on Q l ∧ on R l)

/-- Playfair's parallel postulate: for every line `l` and point `P` off it, some line through
`P` shares no point with `l`. -/
def Playfair {Pt Ln : Type} (on : Pt → Ln → Bool) : Prop :=
  ∀ l P, ¬ on P l → ∃ m, on P m ∧ ∀ X, ¬ (on X l ∧ on X m)

/-- The Fano plane: points `0, …, 6`; line `l` is the `l`-th triple in the list. -/
def fano (P l : Fin 7) : Bool :=
  ([[0, 1, 2], [0, 3, 4], [0, 5, 6], [1, 3, 5], [1, 4, 6], [2, 3, 6], [2, 4, 5]]
    : List (List (Fin 7))).getD l.val [] |>.contains P

/-- The four-point plane: points `0, …, 3`; its six lines are the six pairs of points. -/
def fourPoint (P : Fin 4) (l : Fin 6) : Bool :=
  ([[0, 1], [2, 3], [0, 2], [1, 3], [0, 3], [1, 2]]
    : List (List (Fin 4))).getD l.val [] |>.contains P

/-! ## Propositions -/

/-- In the Fano plane every two lines meet, so Playfair fails. -/
proposition fano_not_playfair : ¬ Playfair fano := by
  unfold Playfair
  decide

/-- In the four-point plane each line has exactly one parallel, so Playfair holds. -/
proposition fourPoint_playfair : Playfair fourPoint := by
  unfold Playfair
  decide

/-! ## Lemmas -/

/-- The Fano plane satisfies the incidence axioms. -/
lemma fano_isIncidencePlane : IsIncidencePlane fano :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- The four-point plane satisfies the incidence axioms. -/
lemma fourPoint_isIncidencePlane : IsIncidencePlane fourPoint :=
  ⟨by decide, by decide, by decide, by decide⟩

/-! ## Theorem -/

/-- **The parallel postulate is independent of the incidence axioms.** It fails in the Fano
plane and holds in the four-point plane, so the axioms can neither prove nor refute it. -/
theorem playfair_independent :
    (¬ ∀ (Pt Ln : Type) (on : Pt → Ln → Bool), IsIncidencePlane on → Playfair on) ∧
    (¬ ∀ (Pt Ln : Type) (on : Pt → Ln → Bool), IsIncidencePlane on → ¬ Playfair on) :=
  ⟨fun h => fano_not_playfair (h _ _ fano fano_isIncidencePlane),
   fun h => h _ _ fourPoint fourPoint_isIncidencePlane fourPoint_playfair⟩

#print axioms playfair_independent
