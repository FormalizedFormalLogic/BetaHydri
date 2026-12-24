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

/-- Löb's theorem.

- [Vis82] -/
theorem löb_theorem {σ : Sentenceᵢ ℒₒᵣ} (h : T ⊢ T.fefermanProvability σ 🡒 σ) : T ⊢ σ :=
  Provabilityᵢ.löb_theorem h

/-- Formalized Löb's theorem.

- [Vis82] -/
theorem formalized_löb_theorem {σ : Sentenceᵢ ℒₒᵣ} :
    𝗛𝗔 ⊢ T.fefermanProvability (T.fefermanProvability σ 🡒 σ) 🡒 T.fefermanProvability σ :=
  Provabilityᵢ.formalized_löb_theorem

end Theoryᵢ

namespace Arithmetic.HeytingArithmetic

lemma models_of_provable_toIntuitionistic {σ : ArithmeticSentence} (h : 𝗛𝗔 ⊢ σⁱ) :
    ℕ↓[ℒₒᵣ] ⊧ σ := by
  simpa [models_iff] using InductionCalculus.eval_nat_of_provable (provable_iff.mp h)

instance : Consistent 𝗛𝗔 :=
  consistent_iff_unprovable_bot.mpr fun h ↦ by
    simpa using InductionCalculus.eval_nat_of_provable (provable_iff.mp h)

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
