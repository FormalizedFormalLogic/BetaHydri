module

public import BetaHydri.FirstOrder.Arithmetic.HA.FixedPoint
public import BetaHydri.FirstOrder.Arithmetic.HA.Slash
public import BetaHydri.FirstOrder.Incompleteness.Intuitionistic.Definability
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
theorem consistent_unprovable [Consistent T] : T ⊬ T.fefermanProvability.con :=
  Provabilityᵢ.con_unprovable

end Theoryᵢ

namespace Arithmetic.HeytingArithmetic

instance : 𝗛𝗔.fefermanProvability.Reflection where
  refl {σ} h := by
    rw [fefermanProvability_apply] at h
    apply fefermanProvableᵢ_formula_iff.mp
    simpa [models_iff] using models_of_provable_toIntuitionistic h

instance : 𝗛𝗔.fefermanProvability.MarkovRule where
  MR {σ} h := by
    rw [fefermanProvability_apply] at h ⊢
    exact provable_of_provable_dneg (k := 0) (hierarchy_fefermanProvabilityPredᵢ 𝗛𝗔 σ) h

/-- The consistency of `𝗛𝗔` is irrefutable in `𝗛𝗔`.
- [Vis82] -/
theorem inconsistent_unprovable : 𝗛𝗔 ⊬ ∼𝗛𝗔.fefermanProvability.con :=
  Provabilityᵢ.con_unrefutable

end Arithmetic.HeytingArithmetic

end FFL.FirstOrder
