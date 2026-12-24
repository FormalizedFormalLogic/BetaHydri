module

public import BetaHydri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.FreeVariables
public import BetaHydri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Proof.Coding
public import BetaHydri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Theory
public import BetaHydri.FirstOrder.Arithmetic.HA.Conservativity
public import BetaHydri.FirstOrder.Incompleteness.ProvabilityAbstraction.Intuitionistic.Basic

/-!
# Feferman provability for intuitionistic arithmetic

The provability predicate over `LJ` of a set of intuitionistic sentences represented by an arbitrary
arithmetical formula. For a theory presented by a `𝚺ᴬ₁`-formula it is a provability predicate over
`𝗛𝗔`, which satisfies the derivability conditions D1 and D2.

- [Vis82]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `p` is derivable in `LJ` from finitely many sentences satisfying `τ`. -/
def FefermanProvableᵢ (τ : ArithmeticSemisentence 1) (p : V) : Prop :=
  ∃ s : V, (∀ a ∈ s, IsSentenceᵢ ℒₒᵣ a ∧ V ⊧/![a] τ) ∧ Derivableᵢ ℒₒᵣ s p

noncomputable def fefermanProvableᵢ (τ : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “p. ∃ s, (∀ a ∈' s, !(isSentenceᵢ ℒₒᵣ).sigma a ∧ !τ a) ∧ !(derivableᵢ ℒₒᵣ) s p”

noncomputable abbrev fefermanProvabilityPredᵢ (τ : ArithmeticSemisentence 1)
    (σ : Sentenceᵢ ℒₒᵣ) : ArithmeticSentence := (fefermanProvableᵢ τ)/[⌜σ⌝]

variable {τ τ' : ArithmeticSemisentence 1}

@[simp, grind =]
lemma models_fefermanProvableᵢ_iff {p : V} :
    V ⊧/![p] (fefermanProvableᵢ τ) ↔ FefermanProvableᵢ τ p := by
  simp [fefermanProvableᵢ, FefermanProvableᵢ]

lemma hierarchy_fefermanProvableᵢ {m : ℕ} (hτ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1) τ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1) (fefermanProvableᵢ τ) := by
  have h₁ (n : ℕ) (θ : 𝚺ᴬ₁.Semisentence n) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1) θ.val :=
    θ.sigma_prop.mono (by simp)
  simp [fefermanProvableᵢ, hτ, h₁]

namespace FefermanProvableᵢ

variable {p q : V}

@[grind →]
lemma isFormulaᵢ (h : FefermanProvableᵢ τ p) : IsFormulaᵢ ℒₒᵣ p := by
  obtain ⟨s, -, h⟩ := h
  exact h.isFormulaᵢ

@[grind .]
lemma of_axiom (hp : IsSentenceᵢ ℒₒᵣ p) (h : V ⊧/![p] τ) : FefermanProvableᵢ τ p := by
  use {p}
  and_intros
  · intro a ha
    obtain rfl : a = p := by simpa using ha
    exact ⟨hp, h⟩
  · exact .initial (IsFormulaSetᵢ.singleton.mpr hp.isFormulaᵢ) (by simp)

lemma mono (h : ∀ a : V, IsSentenceᵢ ℒₒᵣ a → V ⊧/![a] τ → V ⊧/![a] τ') :
    FefermanProvableᵢ τ p → FefermanProvableᵢ τ' p := by
  rintro ⟨s, hs, d⟩
  exact ⟨s, fun a ha ↦ ⟨(hs a ha).1, h a (hs a ha).1 (hs a ha).2⟩, d⟩

@[grind →]
lemma mp (h₁ : FefermanProvableᵢ τ (p ^🡒 q)) (h₂ : FefermanProvableᵢ τ p) :
    FefermanProvableᵢ τ q := by
  obtain ⟨s₁, hs₁, d₁⟩ := h₁
  obtain ⟨s₂, hs₂, d₂⟩ := h₂
  have hs : ∀ a ∈ s₁ ∪ s₂, IsSentenceᵢ ℒₒᵣ a ∧ V ⊧/![a] τ := by
    intro a ha
    exact (mem_cup_iff.mp ha).elim (hs₁ a) (hs₂ a)
  have hf : IsFormulaSetᵢ ℒₒᵣ (s₁ ∪ s₂) := fun a ha ↦ (hs a ha).1.isFormulaᵢ
  use s₁ ∪ s₂, hs
  apply Derivableᵢ.mp (p := p)
  · exact .weakening hf (fun a ha ↦ mem_cup_iff.mpr <| .inl ha) d₁
  · exact .weakening hf (fun a ha ↦ mem_cup_iff.mpr <| .inr ha) d₂

lemma and (h₁ : FefermanProvableᵢ τ p) (h₂ : FefermanProvableᵢ τ q) :
    FefermanProvableᵢ τ (p ^⋏ q) := by
  obtain ⟨s₁, hs₁, d₁⟩ := h₁
  obtain ⟨s₂, hs₂, d₂⟩ := h₂
  have hs : ∀ a ∈ s₁ ∪ s₂, IsSentenceᵢ ℒₒᵣ a ∧ V ⊧/![a] τ := by
    intro a ha
    exact (mem_cup_iff.mp ha).elim (hs₁ a) (hs₂ a)
  have hf : IsFormulaSetᵢ ℒₒᵣ (s₁ ∪ s₂) := fun a ha ↦ (hs a ha).1.isFormulaᵢ
  use s₁ ∪ s₂, hs
  apply Derivableᵢ.andRight
  · exact .weakening hf (fun a ha ↦ mem_cup_iff.mpr <| .inl ha) d₁
  · exact .weakening hf (fun a ha ↦ mem_cup_iff.mpr <| .inr ha) d₂

lemma specialize {t : V} (h : FefermanProvableᵢ τ (^∀ p)) (ht : IsTerm ℒₒᵣ t) :
    FefermanProvableᵢ τ (substs1ᵢ ℒₒᵣ t p) := by
  obtain ⟨s, hs, d⟩ := h
  have hp : IsSemiformulaᵢ ℒₒᵣ 1 p := by simpa using d.isFormulaᵢ
  have hf : IsFormulaSetᵢ ℒₒᵣ (insert (substs1ᵢ ℒₒᵣ t p) (insert (^∀ p) s)) := by
    simp [IsSemiformulaᵢ.substs1 ht hp, hp, d.isFormulaSetᵢ]
  use s, hs
  apply d.cut
  exact .allLeft (p := p) (by simp) ht (.initial hf (by simp))

lemma exs {t : V} (hp : IsSemiformulaᵢ ℒₒᵣ 1 p) (ht : IsTerm ℒₒᵣ t)
    (h : FefermanProvableᵢ τ (substs1ᵢ ℒₒᵣ t p)) : FefermanProvableᵢ τ (^∃ p) := by
  obtain ⟨s, hs, d⟩ := h
  exact ⟨s, hs, d.exsRight hp ht⟩

lemma of_provable {T : ArithmeticTheoryᵢ} {σ : Sentenceᵢ ℒₒᵣ}
    (hT : ∀ π ∈ T, V ⊧/![(⌜π⌝ : V)] τ) (h : T ⊢ σ) : FefermanProvableᵢ τ (⌜σ⌝ : V) := by
  obtain ⟨⟨Γ, hΓ, d⟩⟩ := h
  have code : ∃ s : V, ∀ x, x ∈ s ↔ ∃ π ∈ Γ, x = ⌜π⌝ := by
    clear hΓ d
    induction Γ using Multiset.induction_on with
    | empty => exact ⟨∅, by simp⟩
    | cons π Γ ih =>
      obtain ⟨s, hs⟩ := ih
      exact ⟨insert ⌜π⌝ s, by simp [hs]⟩
  obtain ⟨s, hs⟩ := code
  have h : ∀ a ∈ s, IsSentenceᵢ ℒₒᵣ a ∧ V ⊧/![a] τ := by
    intro a ha
    obtain ⟨π, hπ, rfl⟩ := (hs a).mp ha
    exact ⟨.quote π, hT π (hΓ π hπ)⟩
  use s, h
  apply Derivableᵢ.of_derivation d fun a ha ↦ (h a ha).1.isFormulaᵢ
  intro φ hφ
  obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.mp hφ
  exact (hs _).mpr ⟨π, hπ, rfl⟩

end FefermanProvableᵢ

@[grind =]
theorem FefermanProvableᵢ.standard_iff {σ : Sentenceᵢ ℒₒᵣ} :
    FefermanProvableᵢ τ (⌜σ⌝ : ℕ) ↔
      ({π : Sentenceᵢ ℒₒᵣ | ℕ ⊧/![⌜π⌝] τ} : ArithmeticTheoryᵢ) ⊢ σ := by
  constructor
  · rintro ⟨s, hs, d⟩
    apply Theoryᵢ.provable_iff_derivable.mpr
    apply (Derivableᵢ.sound (φ := (σ : Propositionᵢ ℒₒᵣ)) d).mono
    intro ψ hψ
    obtain ⟨hψ', hτ⟩ := hs _ hψ
    obtain ⟨π, hπ⟩ := hψ'.sound
    obtain rfl : Rewriting.emb π = ψ := (Semiformulaᵢ.quote_inj_iff (V := ℕ)).mp hπ
    exact ⟨π, hτ, rfl⟩
  · exact of_provable fun _ h ↦ h

/-! ## Theories with a `𝚺ᴬ₁`-presentation -/

section

open FFL.Entailment HeytingArithmetic ProvabilityAbstraction Theoryᵢ

variable {T : ArithmeticTheoryᵢ} [T.Presentation 𝚺 1] {σ π : Sentenceᵢ ℒₒᵣ}

@[grind =]
lemma fefermanProvableᵢ_formula_iff :
    FefermanProvableᵢ (Presentation.formula T).val (⌜σ⌝ : ℕ) ↔ T ⊢ σ := by
  have h : ({π | ℕ ⊧/![⌜π⌝] (Presentation.formula T).val} : ArithmeticTheoryᵢ) = T :=
    Set.ext Presentation.mem_iff
  rw [FefermanProvableᵢ.standard_iff, h]

variable (T σ) in
@[simp, grind .]
lemma hierarchy_fefermanProvabilityPredᵢ :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (fefermanProvabilityPredᵢ (Presentation.formula T).val σ) := by
  simp [hierarchy_fefermanProvableᵢ (Presentation.formula T).sigma_prop]

lemma provable_fefermanProvabilityPredᵢ (h : T ⊢ σ) :
    𝗜𝚺₁ ⊢ fefermanProvabilityPredᵢ (Presentation.formula T).val σ :=
  sigma_one_completeness (hierarchy_fefermanProvabilityPredᵢ T σ) <| by
    simpa [models_iff] using fefermanProvableᵢ_formula_iff.mpr h

lemma provable_fefermanProvabilityPredᵢ_imp (τ : ArithmeticSemisentence 1)
    (σ π : Sentenceᵢ ℒₒᵣ) :
    𝗜𝚺₁ ⊢ fefermanProvabilityPredᵢ τ (σ 🡒 π) 🡒 fefermanProvabilityPredᵢ τ σ 🡒
      fefermanProvabilityPredᵢ τ π :=
  complete 𝗜𝚺₁ _ fun (V : Type) _ _ ↦ by
    simpa [models_iff] using fun h₁ h₂ ↦ FefermanProvableᵢ.mp (V := V) (τ := τ) h₁ h₂

private lemma toIntuitionistic_fefermanProvableᵢ_subst (τ : ArithmeticSemisentence 1)
    (σ : Sentenceᵢ ℒₒᵣ) :
    (fefermanProvableᵢ τ)ⁱ/[⌜σ⌝] = (fefermanProvabilityPredᵢ τ σ)ⁱ :=
  (Semiformula.toIntuitionistic_rew _ _).symm

variable (T) in
noncomputable def _root_.FFL.FirstOrder.Theoryᵢ.fefermanProvability : Provabilityᵢ 𝗛𝗔 T where
  prov := (fefermanProvableᵢ (Presentation.formula T).val)ⁱ
  bew_def {σ} h := by
    rw [toIntuitionistic_fefermanProvableᵢ_subst]
    apply provable_of_models_sigma1 (hierarchy_fefermanProvabilityPredᵢ T σ)
    simpa [models_iff] using fefermanProvableᵢ_formula_iff.mpr h

@[grind =]
lemma fefermanProvability_apply :
    T.fefermanProvability σ = (fefermanProvabilityPredᵢ (Presentation.formula T).val σ)ⁱ :=
  toIntuitionistic_fefermanProvableᵢ_subst _ σ

instance : T.fefermanProvability.HBL2 where
  D2 {σ π} := by
    have h := CK_iff_CC.mpr <| WeakerThan.pbl (𝓢 := 𝗜𝚺₁) (𝓣 := 𝗣𝗔) <|
      provable_fefermanProvabilityPredᵢ_imp (Presentation.formula T).val σ π
    simp only [fefermanProvability_apply]
    exact CK_iff_CC.mp <|
      provable_imp_of_peano (k := 0) (hierarchy_fefermanProvabilityPredᵢ T π) h

end

end FFL.FirstOrder.Arithmetic.Bootstrapping
