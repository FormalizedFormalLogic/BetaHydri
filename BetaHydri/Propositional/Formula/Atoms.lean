module

public import Foundation.Propositional.Formula.Basic
public import Foundation.Vorspiel.Multiset

/-!
# Propositional variables occurring in a formula
-/

@[expose] public section

namespace FFL.Propositional.Formula

variable {α : Type*} {A B : Formula α} {a : α}

/-- The occurrences of propositional variables in a formula. -/
def atoms : Formula α → Multiset α
  | #a    => ⦃a⦄
  | ⊥     => 0
  | A 🡒 B => A.atoms + B.atoms
  | A ⋏ B => A.atoms + B.atoms
  | A ⋎ B => A.atoms + B.atoms

@[simp, grind =] lemma atoms_atom : (#a : Formula α).atoms = ⦃a⦄ := rfl
@[simp, grind =] lemma atoms_bot : (⊥ : Formula α).atoms = 0 := rfl
@[simp, grind =] lemma atoms_imp : (A 🡒 B).atoms = A.atoms + B.atoms := rfl
@[simp, grind =] lemma atoms_and : (A ⋏ B).atoms = A.atoms + B.atoms := rfl
@[simp, grind =] lemma atoms_or : (A ⋎ B).atoms = A.atoms + B.atoms := rfl
@[simp, grind =] lemma atoms_neg : (∼A).atoms = A.atoms := add_zero _
@[simp, grind =] lemma atoms_top : (⊤ : Formula α).atoms = 0 := add_zero _

end FFL.Propositional.Formula

end
