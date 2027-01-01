module

public import BetaHydri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Coding

/-!
# Presentations of intuitionistic theories
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Theoryᵢ

variable {L : Language} [L.Encodable] [L.LORDefinable]

class Presentation (T : Theoryᵢ L) (Γ : outParam Polarity) (s : outParam ℕ) where
  formula (T) : Γᴬ_[s].Semisentence 1
  mem_iff : ∀ σ : Sentenceᵢ L, ℕ ⊧/![⌜σ⌝] formula.val ↔ σ ∈ T

namespace Presentation

open Arithmetic Bootstrapping

variable {T U : Theoryᵢ L}

noncomputable instance empty : (∅ : Theoryᵢ L).Presentation 𝚺 1 where
  formula := .mkSigma “x. x ≠ x”
  mem_iff σ := by simp

noncomputable instance singleton (σ : Sentenceᵢ L) : ({σ} : Theoryᵢ L).Presentation 𝚺 1 where
  formula := .mkSigma “x. x = ↑(Encodable.encode σ)”
  mem_iff π := by simp [Sentenceᵢ.quote_eq_encode]

noncomputable instance union [T.Presentation 𝚺 1] [U.Presentation 𝚺 1] :
    (T ∪ U).Presentation 𝚺 1 where
  formula := formula T ⋎ formula U
  mem_iff σ := by
    rw [Bounding.HierarchySymbol.Semiformula.val_or, LogicalConnective.HomClass.map_or]
    exact or_congr (mem_iff σ) (mem_iff σ)

noncomputable instance insert (σ : Sentenceᵢ L) [T.Presentation 𝚺 1] :
    (Insert.insert σ T).Presentation 𝚺 1 where
  formula := formula {σ} ⋎ formula T
  mem_iff π := by
    rw [Bounding.HierarchySymbol.Semiformula.val_or, LogicalConnective.HomClass.map_or]
    exact or_congr ((mem_iff (T := {σ}) π).trans Set.mem_singleton_iff) (mem_iff π)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

@[simp, grind =]
lemma models_formula_insert_iff (σ : Sentenceᵢ L) [T.Presentation 𝚺 1] {a : V} :
    V ⊧/![a] (formula (Insert.insert σ T)).val ↔ a = ⌜σ⌝ ∨ V ⊧/![a] (formula T).val := by
  change V ⊧/![a] (formula {σ} ⋎ formula T : 𝚺ᴬ₁.Semisentence 1).val ↔ _
  rw [Bounding.HierarchySymbol.Semiformula.val_or, LogicalConnective.HomClass.map_or]
  exact or_congr_left (by simp [formula, Sentenceᵢ.quote_eq_encode])

end Presentation

end FFL.FirstOrder.Theoryᵢ
