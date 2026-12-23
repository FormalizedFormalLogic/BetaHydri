module

public import BetaHydri.FirstOrder.Incompleteness.ProvabilityAbstraction.Intuitionistic.Basic
public import BetaHydri.IntuitionisticProvabilityLogic.Formula

/-!
# Arithmetical interpretations of intuitionistic modal formulas

A realization assigns a sentence to each propositional variable, and the interpretation of a
formula sends `□` to an abstract provability predicate.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open FirstOrder FirstOrder.ProvabilityAbstraction Formula

variable {α : Type*} {L : Language} [L.ReferenceableByᵢ L] {S₀ S : Type*}
  [Entailment S₀ (Sentenceᵢ L)] [Entailment S (Sentenceᵢ L)] {𝓢₀ : S₀} {𝓢 : S}

/-- An assignment of a sentence to each propositional variable. -/
structure Realization (α : Type*) (L : Language) where
  val : α → Sentenceᵢ L

namespace Formula

/-- The interpretation of a formula under a realization, with `□` read as `𝔅`. -/
@[simp, grind]
def interpret (f : Realization α L) (𝔅 : Provabilityᵢ 𝓢₀ 𝓢) : Formula α → Sentenceᵢ L
  | #a    => f.val a
  | ⊥     => ⊥
  | A ⋏ B => A.interpret f 𝔅 ⋏ B.interpret f 𝔅
  | A ⋎ B => A.interpret f 𝔅 ⋎ B.interpret f 𝔅
  | A 🡒 B => A.interpret f 𝔅 🡒 B.interpret f 𝔅
  | □A    => 𝔅 (A.interpret f 𝔅)

end Formula

end FFL.IntuitionisticProvabilityLogic
