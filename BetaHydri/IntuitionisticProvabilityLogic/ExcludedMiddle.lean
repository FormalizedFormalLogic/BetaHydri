module

public import BetaHydri.IntuitionisticProvabilityLogic.Kripke.Basic
public import BetaHydri.IntuitionisticProvabilityLogic.ToClassical
public import Foundation.ProvabilityLogic.Kripke.Basic

/-!
# Classical modal logics as intuitionistic modal logics with excluded middle

A normal logic with excluded middle is the classical normal logic with the classical readings of
its axioms, and a classical Kripke model is a Kripke model whose intuitionistic order is equality.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment ProvabilityLogic.Formula

variable {α : Type*} {A : Formula α} {𝔸 : Set (Formula α)}

namespace Logic.normalOf

instance : HasAxiomLEM (normalOf (𝔸 ∪ {A ⋎ ∼A | A})) := ⟨fun {A} ↦ axm <| .inr ⟨A, rfl⟩⟩

lemma toClassical {𝔹 : Set (ProvabilityLogic.Formula α)}
    (h𝔸 : ∀ B ∈ 𝔸, ProvabilityLogic.Logic.normalOf 𝔹 ⊢ Bᶜ) (h : normalOf 𝔸 ⊢ A) :
    ProvabilityLogic.Logic.normalOf 𝔹 ⊢ Aᶜ := by
  induction (h : NormalOf 𝔸 A) with
  | axm hA => exact h𝔸 _ hA
  | mdp _ _ ih₁ ih₂ => exact ProvabilityLogic.Logic.normalOf.mdp ih₁ ih₂
  | nec _ ih => exact ProvabilityLogic.Logic.normalOf.nec ih
  | verum => exact ProvabilityLogic.Logic.normalOf.verum
  | implyK => exact ProvabilityLogic.Logic.normalOf.implyK
  | implyS => exact ProvabilityLogic.Logic.normalOf.implyS
  | andElimL => exact ProvabilityLogic.Logic.normalOf.andElimL
  | andElimR => exact ProvabilityLogic.Logic.normalOf.andElimR
  | andIntro => exact ProvabilityLogic.Logic.normalOf.andIntro
  | orIntroL => exact ProvabilityLogic.Logic.normalOf.orIntroL
  | orIntroR => exact ProvabilityLogic.Logic.normalOf.orIntroR
  | orElim => exact ProvabilityLogic.Logic.normalOf.orElim
  | efq => exact Entailment.efq
  | axiomK => exact ProvabilityLogic.Logic.normalOf.axiomK

lemma toIntuitionistic {𝔹 : Set (ProvabilityLogic.Formula α)} {B : ProvabilityLogic.Formula α}
    (h𝔹 : ∀ C ∈ 𝔹, normalOf (𝔸 ∪ {A ⋎ ∼A | A}) ⊢ Cⁱ)
    (h : ProvabilityLogic.Logic.normalOf 𝔹 ⊢ B) : normalOf (𝔸 ∪ {A ⋎ ∼A | A}) ⊢ Bⁱ := by
  classical
  induction (h : ProvabilityLogic.Logic.NormalOf 𝔹 B) with
  | axm hB => exact h𝔹 _ hB
  | mdp _ _ ih₁ ih₂ => exact mdp ih₁ ih₂
  | nec _ ih => exact nec ih
  | verum => exact verum
  | implyK => exact implyK
  | implyS => exact implyS
  | axiomK => exact axiomK
  | _ =>
    simp only [Axioms.AndElim₁, Axioms.AndElim₂, Axioms.AndInst, Axioms.OrInst₁, Axioms.OrInst₂,
      Axioms.OrElim, Axioms.DNE, toIntuitionistic_imp, toIntuitionistic_and,
      toIntuitionistic_or, toIntuitionistic_neg]
    cl_prover

/-- With excluded middle, `A` is equivalent to the intuitionistic reading of `Aᶜ`. -/
lemma provable_toIntuitionistic_toClassical_iff (A : Formula α) :
    normalOf (𝔸 ∪ {A ⋎ ∼A | A}) ⊢ (Aᶜ)ⁱ 🡘 A := by
  classical
  induction A with
  | atom | falsum => exact E_intro C_id C_id
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    simp only [Formula.toClassical_and, Formula.toClassical_or, Formula.toClassical_imp,
      toIntuitionistic_and, toIntuitionistic_or, toIntuitionistic_imp]
    cl_prover [ihA, ihB]
  | box A ih => exact E_intro (box_mono <| K_left ih) (box_mono <| K_right ih)

/-- A normal logic with excluded middle proves `A` iff the classical normal logic with the classical
readings of its axioms proves `Aᶜ`. -/
theorem provable_union_lem_iff :
    normalOf (𝔸 ∪ {A ⋎ ∼A | A}) ⊢ A ↔ ProvabilityLogic.Logic.normalOf ((·ᶜ) '' 𝔸) ⊢ Aᶜ := by
  constructor
  · apply toClassical
    rintro B (hB | ⟨C, rfl⟩)
    · exact ProvabilityLogic.Logic.normalOf.axm ⟨B, hB, rfl⟩
    · classical
      simp only [Formula.toClassical_or, Formula.toClassical_neg]
      cl_prover
  · intro h
    have h₁ : normalOf (𝔸 ∪ {A ⋎ ∼A | A}) ⊢ (Aᶜ)ⁱ := by
      apply toIntuitionistic _ h
      rintro _ ⟨B, hB, rfl⟩
      exact K_right (provable_toIntuitionistic_toClassical_iff B) ⨀ axm (.inl hB)
    exact K_left (provable_toIntuitionistic_toClassical_iff A) ⨀ h₁

end Logic.normalOf

end FFL.IntuitionisticProvabilityLogic

/-! ### Classical Kripke models -/

namespace FFL.ProvabilityLogic.Kripke.Model

open FFL.IntuitionisticProvabilityLogic
open scoped FFL.IntuitionisticProvabilityLogic.Kripke.Model.World
open scoped FFL.ProvabilityLogic.Kripke.Model.World

variable {κ α : Type*} [Nonempty κ] {K : Model κ α}

/-- The Kripke model of intuitionistic modal logic whose modal relation and valuation are those of
`K` and whose intuitionistic order is equality. -/
@[simps]
def toIntuitionistic (K : Model κ α) : IntuitionisticProvabilityLogic.Kripke.Model κ α where
  IRel' := (· = ·)
  MRel' := K.Rel'
  Val' := K.Val'
  iRel_refl _ := rfl
  iRel_trans := Eq.trans
  val_persistent := by
    rintro x _ a rfl h
    exact h
  mRel_of_iRel_mRel := by
    rintro x _ z rfl h
    exact h

@[simp, grind =]
theorem forces_toIntuitionistic_iff {x : K.World} {A : IntuitionisticProvabilityLogic.Formula α} :
    x ⊩[K.toIntuitionistic] A ↔ x ⊩[K] Aᶜ := by
  induction A generalizing x with
  | atom | falsum => rfl
  | and A B ihA ihB =>
    exact (and_congr ihA ihB).trans Kripke.Model.World.forces_and.symm
  | or A B ihA ihB => exact (or_congr ihA ihB).trans Kripke.Model.World.forces_or.symm
  | imp A B ihA ihB =>
    exact ⟨fun h hA ↦ ihB.mp <| h x rfl <| ihA.mpr hA,
      fun h y (hxy : x = y) hA ↦ hxy ▸ ihB.mpr (h <| ihA.mp <| hxy.symm ▸ hA)⟩
  | box A ih => exact forall_congr' fun y ↦ imp_congr_right fun _ ↦ ih

@[simp, grind .]
lemma toIntuitionistic_models_lem (A : IntuitionisticProvabilityLogic.Formula α) :
    K.toIntuitionistic ⊧ A ⋎ ∼A := by
  intro x
  apply forces_toIntuitionistic_iff.mpr
  exact Kripke.Model.World.forces_or.mpr <| em _

end FFL.ProvabilityLogic.Kripke.Model

end
