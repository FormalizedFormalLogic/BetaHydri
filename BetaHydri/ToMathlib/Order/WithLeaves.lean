module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.Order.Minimal

/-!
# Adding a leaf below every element of a preorder
-/

@[expose] public section

/-- `P` with a new minimal element `leaf x` for each `x : P`, where `leaf x ≤ world y` iff
`x ≤ y`. -/
inductive WithLeaves (P : Type*)
  | world (x : P)
  | leaf (x : P)

namespace WithLeaves

variable {P : Type*}

instance [Nonempty P] : Nonempty (WithLeaves P) := .map world ‹_›

instance [Finite P] : Finite (WithLeaves P) :=
  Finite.of_surjective (Sum.elim world leaf) fun
    | world x => ⟨.inl x, rfl⟩
    | leaf x => ⟨.inr x, rfl⟩

instance [LE P] : LE (WithLeaves P) where
  le
    | world x, world y => x ≤ y
    | leaf x, world y => x ≤ y
    | leaf x, leaf y => x = y
    | world _, leaf _ => False

section LE

variable [LE P] {x y : P}

@[simp, grind =] lemma world_le_world : world x ≤ world y ↔ x ≤ y := Iff.rfl

@[simp, grind =] lemma leaf_le_world : leaf x ≤ world y ↔ x ≤ y := Iff.rfl

@[simp, grind =] lemma leaf_le_leaf : leaf x ≤ leaf y ↔ x = y := Iff.rfl

@[simp, grind .] lemma not_world_le_leaf : ¬world x ≤ leaf y := id

end LE

instance [Preorder P] : Preorder (WithLeaves P) where
  le_refl
    | world x => le_refl x
    | leaf _ => rfl
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> grind [le_trans]

instance [PartialOrder P] : PartialOrder (WithLeaves P) where
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> grind [le_antisymm]

@[simp, grind .]
lemma isMin_leaf [Preorder P] (x : P) : IsMin (leaf x) := by
  intro y hy
  cases y <;> grind

end WithLeaves

end
