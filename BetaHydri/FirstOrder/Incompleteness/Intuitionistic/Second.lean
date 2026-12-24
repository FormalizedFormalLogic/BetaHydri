module

public import BetaHydri.FirstOrder.Arithmetic.HA.FixedPoint
public import BetaHydri.FirstOrder.Incompleteness.Intuitionistic.SigmaOneCompleteness

@[expose] public section
/-!
# Gödel's second incompleteness theorem for theories containing `𝗛𝗔`
-/

namespace FFL.FirstOrder

open FFL.Entailment ProvabilityAbstraction Arithmetic Bootstrapping

namespace Theoryᵢ

variable (T : ArithmeticTheoryᵢ) [T.Presentation 𝚺 1] [𝗛𝗔 ⪯ T]

/-- Gödel's second incompleteness theorem.
- [Vis82] -/
theorem consistent_unprovable [Consistent T] : T ⊬ T.standardProvability.con :=
  Provabilityᵢ.con_unprovable

end Theoryᵢ

namespace Arithmetic.HeytingArithmetic

/-- The consistency of `𝗛𝗔` is irrefutable in `𝗛𝗔`.
- [Vis82] -/
theorem inconsistent_unprovable : 𝗛𝗔 ⊬ ∼𝗛𝗔.standardProvability.con :=
  Provabilityᵢ.con_unrefutable

end Arithmetic.HeytingArithmetic

end FFL.FirstOrder
