module

public import BetaHydri.IntuitionisticProvabilityLogic.ExcludedMiddle
public import BetaHydri.IntuitionisticProvabilityLogic.iGL.Unprovable
public import Foundation.ProvabilityLogic.GL.Basic

/-!
# `iGL` is strictly included in `GL`

The classical reading of every theorem of `iGL` is a theorem of `GL`, and the converse fails
without excluded middle.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment

namespace Logic.iGL

variable {α : Type*} {A : Formula α}

lemma provable_toClassical_lem (A : Formula α) : 𝐆𝐋 ⊢ (A ⋎ ∼A)ᶜ := by
  simp only [Formula.toClassical_or, Formula.toClassical_neg]
  cl_prover

theorem toClassical (h : 𝐢𝐆𝐋 ⊢ A) : 𝐆𝐋 ⊢ Aᶜ := by
  apply Logic.normalOf.toClassical _ h
  rintro _ (⟨B, rfl⟩ | ⟨B, rfl⟩)
  · exact ProvabilityLogic.Logic.GL.axiom4
  · exact ProvabilityLogic.Logic.GL.axiomL

/-- `iGL` with excluded middle is `GL`. -/
theorem provable_union_lem_iff :
    Logic.normalOf (𝐢𝐆𝐋 ∪ {A ⋎ ∼A | A}) ⊢ A ↔ 𝐆𝐋 ⊢ Aᶜ := by
  constructor
  · intro h
    apply Logic.normalOf.toClassical _ h
    rintro B (hB | ⟨C, rfl⟩)
    · exact toClassical hB
    · exact provable_toClassical_lem C
  · intro h
    have h₁ : Logic.normalOf (𝐢𝐆𝐋 ∪ {A ⋎ ∼A | A}) ⊢ (Aᶜ)ⁱ := by
      apply Logic.normalOf.toIntuitionistic _ h
      rintro _ (⟨B, rfl⟩ | ⟨B, rfl⟩)
      · exact Logic.normalOf.axm <| .inl axiom4
      · exact Logic.normalOf.axm <| .inl axiomL
    exact K_left (Logic.normalOf.provable_toIntuitionistic_toClassical_iff A) ⨀ h₁

/-! ### Classical readings provable in `GL` -/

lemma provable_toClassical_dne (A : Formula α) : 𝐆𝐋 ⊢ (∼∼A 🡒 A)ᶜ := by
  simp only [Formula.toClassical_imp, Formula.toClassical_neg]
  cl_prover

lemma provable_toClassical_box_lem (A : Formula α) : 𝐆𝐋 ⊢ (□(A ⋎ ∼A))ᶜ :=
  ProvabilityLogic.Logic.normalOf.nec <| provable_toClassical_lem A

lemma provable_toClassical_box_dne (A : Formula α) : 𝐆𝐋 ⊢ (□(∼∼A 🡒 A))ᶜ :=
  ProvabilityLogic.Logic.normalOf.nec <| provable_toClassical_dne A

lemma provable_toClassical_neg_box_imp_neg_box_neg_neg (A : Formula α) :
    𝐆𝐋 ⊢ (∼□A 🡒 ∼□(∼∼A))ᶜ := by
  simp only [Formula.toClassical_imp, Formula.toClassical_neg, Formula.toClassical_box]
  have h : 𝐆𝐋 ⊢ □(∼∼Aᶜ) 🡒 □Aᶜ := ProvabilityLogic.Logic.normalOf.box_mono (by cl_prover)
  cl_prover [h]

/-! ### Strict inclusion -/

theorem ssubset_GL : 𝐢𝐆𝐋 ⊂ {A : Formula α | 𝐆𝐋 ⊢ Aᶜ} :=
  (Set.ssubset_iff_of_subset fun _ ↦ toClassical).mpr
    ⟨_, provable_toClassical_lem (□⊥), unprovable_lem_box_bot⟩

end Logic.iGL

end FFL.IntuitionisticProvabilityLogic

end
