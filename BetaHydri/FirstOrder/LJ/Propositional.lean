module

public import BetaHydri.FirstOrder.LJ.Entailment
public import Foundation.Meta.IntProver
public import Foundation.Propositional.Hilbert.Basic

/-!
# Interpretations of propositional formulas in first-order sentences

An interpretation substitutes a sentence for each propositional variable. Intuitionistic
propositional logic is sound for these interpretations in every intuitionistic theory.
-/

@[expose] public section

namespace FFL.Propositional

open FirstOrder FFL.Entailment

variable {α : Type*} {L : Language}

/-- The sentence obtained from a propositional formula by substituting `f a` for each variable
`a`. -/
@[simp, grind]
def Formula.interpret (f : α → Sentenceᵢ L) : Formula α → Sentenceᵢ L
  | #a    => f a
  | ⊥     => ⊥
  | A ⋏ B => A.interpret f ⋏ B.interpret f
  | A ⋎ B => A.interpret f ⋎ B.interpret f
  | A 🡒 B => A.interpret f 🡒 B.interpret f

lemma Hilbert.Int.provable_interpret {T : Theoryᵢ L} {f : α → Sentenceᵢ L} {A : Formula α}
    (h : (Hilbert.Int : Hilbert α) ⊢ A) : T ⊢ A.interpret f := by
  classical
  obtain ⟨p⟩ := h
  induction p with
  | axm hA =>
    obtain ⟨B, rfl⟩ := hA
    exact efq
  | mdp _ _ ih₁ ih₂ => exact ih₁ ⨀ ih₂
  | _ =>
    simp only [Formula.interpret]
    int_prover

end FFL.Propositional

end
