module

public import BetaHydri.IntuitionisticProvabilityLogic.iGL.Arithmetic

/-!
# `𝚺ᴬ₁`-realizations and the `𝚺ᴬ₁`-provability logic

A realization is `𝚺ᴬ₁` if it assigns the intuitionistic reading of a `𝚺ᴬ₁` sentence to every
propositional variable, and the `𝚺ᴬ₁`-provability logic of a theory consists of the formulas whose
interpretations under all such realizations it proves. It contains `𝐢𝐆𝐋` and `a 🡒 □a`.

- [AM18]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment FirstOrder FirstOrder.ProvabilityAbstraction FirstOrder.Arithmetic.Bootstrapping
  Formula
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {α : Type*}

/-- Every variable is sent to the intuitionistic reading of a `𝚺ᴬ₁` sentence.

- [AM18] -/
def Realization.IsSigma1 (f : Realization α ℒₒᵣ) : Prop :=
  ∀ a, ∃ ρ : ArithmeticSentence, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ρ ∧ f.val a = ρⁱ

namespace Formula

variable {A : Formula α}

variable {T : ArithmeticTheoryᵢ} [T.Presentation 𝚺 1] {f : Realization α ℒₒᵣ}

/-- Under a `𝚺ᴬ₁`-realization, a formula whose implications are all inside boxes is interpreted as
the intuitionistic reading of a `𝚺ᴬ₁` sentence.

- [AM18] -/
theorem exists_sigma1_interpret_eq (hf : f.IsSigma1) (hA : A.ImpModalized) :
    ∃ ρ : ArithmeticSentence, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ρ ∧
      A.interpret f T.standardProvability = ρⁱ := by
  induction A with
  | atom a => exact hf a
  | falsum => exact ⟨⊥, by simp, by simp⟩
  | and A B ihA ihB =>
    obtain ⟨ρ, hρ, eρ⟩ := ihA hA.1
    obtain ⟨π, hπ, eπ⟩ := ihB hA.2
    exact ⟨ρ ⋏ π, by simp [hρ, hπ], by simp [eρ, eπ]⟩
  | or A B ihA ihB =>
    obtain ⟨ρ, hρ, eρ⟩ := ihA hA.1
    obtain ⟨π, hπ, eπ⟩ := ihB hA.2
    exact ⟨ρ ⋎ π, by simp [hρ, hπ], by simp [eρ, eπ]⟩
  | imp => exact (not_impModalized_imp hA).elim
  | box A =>
    exact ⟨_, hierarchy_fefermanProvabilityPredᵢ T _, fefermanProvability_apply _⟩

/-- Formalized completeness of the standard provability predicate for the interpretations under
`𝚺ᴬ₁`-realizations of the formulas whose implications are all inside boxes.

- [AM18] -/
theorem provable_interpret_imp_standardProvability [𝗛𝗔 ⪯ T] (hf : f.IsSigma1)
    (hA : A.ImpModalized) :
    𝗛𝗔 ⊢ A.interpret f T.standardProvability 🡒
      T.standardProvability (A.interpret f T.standardProvability) := by
  obtain ⟨ρ, hρ, e⟩ := exists_sigma1_interpret_eq (T := T) hf hA
  rw [e]
  exact provable_imp_fefermanProvability _ hρ

end Formula

end FFL.IntuitionisticProvabilityLogic

namespace FFL.FirstOrder.ArithmeticTheoryᵢ

open _root_.FFL.Entailment ProvabilityAbstraction IntuitionisticProvabilityLogic
  IntuitionisticProvabilityLogic.Formula

variable {α : Type*}

/-- The `𝚺ᴬ₁`-provability logic of `T` for `𝔅`.

- [AM18] -/
def sigma1ProvabilityLogic (T : ArithmeticTheoryᵢ) {T₀ : ArithmeticTheoryᵢ}
    (𝔅 : Provabilityᵢ T₀ T) : Logic α :=
  {A | ∀ f : Realization α ℒₒᵣ, f.IsSigma1 → T ⊢ A.interpret f 𝔅}

theorem provabilityLogic_subset_sigma1ProvabilityLogic (T : ArithmeticTheoryᵢ)
    {T₀ : ArithmeticTheoryᵢ} (𝔅 : Provabilityᵢ T₀ T) :
    (T.provabilityLogic 𝔅 : Logic α) ⊆ T.sigma1ProvabilityLogic 𝔅 :=
  fun _ h f _ ↦ h f

namespace sigma1ProvabilityLogic

variable {T T₀ : ArithmeticTheoryᵢ} {𝔅 : Provabilityᵢ T₀ T}
  {A B : IntuitionisticProvabilityLogic.Formula α}

@[grind →]
lemma mdp (h₁ : (T.sigma1ProvabilityLogic 𝔅 : Logic α) ⊢ A 🡒 B)
    (h₂ : (T.sigma1ProvabilityLogic 𝔅 : Logic α) ⊢ A) :
    (T.sigma1ProvabilityLogic 𝔅 : Logic α) ⊢ B :=
  fun f hf ↦ h₁ f hf ⨀ h₂ f hf

instance : ModusPonens (T.sigma1ProvabilityLogic 𝔅 : Logic α) := ⟨mdp⟩

@[grind ←]
lemma nec [𝔅.HBL1] [T₀ ⪯ T] (h : (T.sigma1ProvabilityLogic 𝔅 : Logic α) ⊢ A) :
    (T.sigma1ProvabilityLogic 𝔅 : Logic α) ⊢ □A :=
  fun f hf ↦ WeakerThan.pbl (𝔅.D1 (h f hf))

/-- The `𝚺ᴬ₁`-provability logic for the standard provability predicate contains `a 🡒 □a`.

- [AM18] -/
theorem provable_atom_imp_box [𝗛𝗔 ⪯ T] [T.Presentation 𝚺 1] (a : α) :
    (T.sigma1ProvabilityLogic T.standardProvability : Logic α) ⊢ #a 🡒 □(#a) :=
  fun _ hf ↦ WeakerThan.pbl (provable_interpret_imp_standardProvability hf impModalized_atom)

end sigma1ProvabilityLogic

end FFL.FirstOrder.ArithmeticTheoryᵢ

namespace FFL.IntuitionisticProvabilityLogic

open FirstOrder FirstOrder.ProvabilityAbstraction

variable {α : Type*}

/-- `𝐢𝐆𝐋` is contained in the `𝚺ᴬ₁`-provability logic of `T` for `𝔅`.

- [AM18] -/
theorem Logic.iGL.subset_sigma1ProvabilityLogic {T T₀ : ArithmeticTheoryᵢ} [Diagonalizationᵢ T₀]
    [T₀ ⪯ T] {𝔅 : Provabilityᵢ T₀ T} [𝔅.HBL] :
    (𝐢𝐆𝐋 : Logic α) ⊆ T.sigma1ProvabilityLogic 𝔅 :=
  Set.Subset.trans subset_provabilityLogicRelativeTo
    (T.provabilityLogic_subset_sigma1ProvabilityLogic 𝔅)

end FFL.IntuitionisticProvabilityLogic

end
