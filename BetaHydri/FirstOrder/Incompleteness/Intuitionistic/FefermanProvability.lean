module

public import BetaHydri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.FreeVariables
public import BetaHydri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Proof.Coding
public import BetaHydri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Theory
public import BetaHydri.FirstOrder.Arithmetic.HA.Conservativity
public import BetaHydri.FirstOrder.Arithmetic.HA.Slash
public import BetaHydri.FirstOrder.Incompleteness.Intuitionistic.Definability
public import BetaHydri.FirstOrder.Incompleteness.ProvabilityAbstraction.Intuitionistic.Basic
public import BetaHydri.FirstOrder.Kripke.Completeness
public import BetaHydri.FirstOrder.Kripke.Truth

/-!
# Feferman provability for intuitionistic arithmetic

The provability predicate over `LJ` of a set of intuitionistic sentences represented by an arbitrary
arithmetical formula. For a presentation of a theory it satisfies the derivability condition D2 in
`𝗛𝗔`, and D1 if the presentation is `𝚺ᴬ₁`.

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

/-! ## The derivability condition D2 in `𝗛𝗔` -/

section

open FFL.Entailment HeytingArithmetic Kripke.Structure

open scoped FFL.FirstOrder.KripkeStructure

variable {K : Kripke.Structure ℒₒᵣ} {w : K} {n : ℕ} {bv : Fin n → K.Carrier}

variable {σ π : Sentenceᵢ ℒₒᵣ}

/-- `x ∈ s`, together with the bound of the quantifier `∀ x ∈' s`. -/
private def bmem : ArithmeticSemisentence 2 := “x s. x < s ∧ x ∈ s”

private lemma forces_ballIn {i : Fin n} {φ : ArithmeticSemisentence (n + 1)} :
    w ⊩[bv|Empty.elim] (ballIn #i φ)ⁱ ↔ ∀ v ≤ w, ∀ x ∈ K.Domain v,
      v ⊩[![x, bv i]|Empty.elim] (∼bmem)ⁱ ∨ v ⊩[x :> bv|Empty.elim] φⁱ := by
  have e : (ballIn #i φ : ArithmeticSemisentence n) =
      ∀¹ ((∼“x s. x < s” : ArithmeticSemisentence 2) ⇜ ![#0, #i.succ] ⋎
        ((∼“x s. x ∈ s” : ArithmeticSemisentence 2) ⇜ ![#0, #i.succ] ⋎ φ)) := by
    have h : φ ⇜ (FirstOrder.Semiterm.bvar : Fin (n + 1) → ClosedSemiterm ℒₒᵣ (n + 1)) = φ := by
      have : Rew.subst (FirstOrder.Semiterm.bvar : Fin (n + 1) → ClosedSemiterm ℒₒᵣ (n + 1)) =
          Rew.id := by
        ext x <;> simp
      simp [Rewriting.subst, this]
    simp [ballIn, Semiformula.ballLT, h]
    rfl
  have hs (χ : ArithmeticSemisentence 2) (v : K) (x : K.Carrier) :
      v ⊩[x :> bv|Empty.elim] (χ ⇜ ![#0, #i.succ])ⁱ ↔ v ⊩[![x, bv i]|Empty.elim] χⁱ := by
    apply (Forces.toIntuitionistic_subst fun j ↦ by cases j using Fin.cases <;> simp).trans
    apply iff_of_eq
    congr 1
    funext j
    cases j using Fin.cases <;> simp
  have hb : (∼bmem)ⁱ = (∼“x s. x < s” : ArithmeticSemisentence 2)ⁱ ⋎
      (∼“x s. x ∈ s” : ArithmeticSemisentence 2)ⁱ := by simp [bmem]
  simp only [e, hb, Semiformula.toIntuitionistic_all, Semiformula.toIntuitionistic_or,
    Forces.all, Forces.or, hs, or_assoc]

private lemma forces_fefermanProvableᵢ {τ : ArithmeticSemisentence 1} {p : K.Carrier} :
    w ⊩[![p]|Empty.elim] (fefermanProvableᵢ τ)ⁱ ↔ ∃ s ∈ K.Domain w,
      (∀ v ≤ w, ∀ x ∈ K.Domain v, v ⊩[![x, s]|Empty.elim] (∼bmem)ⁱ ∨
        v ⊩[![x]|Empty.elim] (isSentenceᵢ ℒₒᵣ).sigma.valⁱ ∧ v ⊩[![x]|Empty.elim] τⁱ) ∧
      w ⊩[![s, p]|Empty.elim] (derivableᵢ ℒₒᵣ).valⁱ := by
  have h₁ (χ : ArithmeticSemisentence 1) (v : K) (x s : K.Carrier) :
      v ⊩[![x, s, p]|Empty.elim] (χ ⇜ ![#0])ⁱ ↔ v ⊩[![x]|Empty.elim] χⁱ := by
    apply (Forces.toIntuitionistic_subst (by simp)).trans
    simp [Matrix.constant_eq_singleton]
  have h₂ (χ : ArithmeticSemisentence 2) (s : K.Carrier) :
      w ⊩[![s, p]|Empty.elim] (χ ⇜ ![#0, #1])ⁱ ↔ w ⊩[![s, p]|Empty.elim] χⁱ := by
    apply (Forces.toIntuitionistic_subst fun j ↦ by cases j using Fin.cases <;> simp).trans
    apply iff_of_eq
    congr 1
    funext j
    cases j using Fin.cases <;> simp
  simp only [fefermanProvableᵢ, Semiformula.toIntuitionistic_exs,
    Semiformula.toIntuitionistic_and, Forces.ex, Forces.and,
    forces_ballIn, h₁, h₂]
  simp

private lemma forces_subst_quote {φ : Semisentenceᵢ ℒₒᵣ 1} {t : ClosedSemiterm ℒₒᵣ 0} {v : K}
    (hv : v ≤ w) : v ⊩[![]|Empty.elim] φ/[t] ↔
      v ⊩[![K.val w ![] Empty.elim t]|Empty.elim] φ := by
  have h (v : K) : K.Stable v ![] Empty.elim t :=
    stable_of_mem (fun i ↦ i.elim0) (fun x ↦ x.elim) t
  rw [Forces.subst₁ (h v), h w v hv]

/-- The variable `#i` codes a set of formulas from which `σ` is derivable. -/
private noncomputable def derFrom (σ : Sentenceᵢ ℒₒᵣ) (i : Fin n) : ArithmeticSemisentence n :=
  (derivableᵢ ℒₒᵣ).val ⇜ ![#i, Rew.subst ![] (⌜σ⌝ : ClosedSemiterm ℒₒᵣ 0)]

private lemma forces_derFrom {i : Fin n} {v : K} (hv : v ≤ w) :
    v ⊩[bv|Empty.elim] (derFrom σ i)ⁱ ↔
      v ⊩[![bv i, K.val w ![] Empty.elim ⌜σ⌝]|Empty.elim] (derivableᵢ ℒₒᵣ).valⁱ := by
  have h (v : K) : K.val v bv Empty.elim (Rew.subst ![] (⌜σ⌝ : ClosedSemiterm ℒₒᵣ 0)) =
      K.val v ![] Empty.elim ⌜σ⌝ := by
    apply (Semiterm.val_rew (s := K.str v) _ _).trans
    congr 1
    exact Subsingleton.elim _ _
  have hs (v : K) : K.Stable v ![] Empty.elim (⌜σ⌝ : ClosedSemiterm ℒₒᵣ 0) :=
    stable_of_mem (fun i ↦ i.elim0) (fun x ↦ x.elim) _
  have ht : ∀ j, K.Stable v bv Empty.elim
      ((![#i, Rew.subst ![] (⌜σ⌝ : ClosedSemiterm ℒₒᵣ 0)] : Fin 2 → ClosedSemiterm ℒₒᵣ n) j) := by
    intro j u hu
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact (h u).trans <| (hs v u hu).trans (h v).symm
  apply (Forces.toIntuitionistic_subst ht).trans
  apply iff_of_eq
  congr 1
  funext j
  cases j using Fin.cases with
  | zero => simp
  | succ j =>
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact (h v).trans (hs w v hv)

private lemma not_forces_neg_bmem {x s : K.Carrier} (hx : x ∈ K.Domain w) (hs : s ∈ K.Domain w)
    (h : w ⊩[![x, s]|Empty.elim] bmemⁱ) : w ⊮[![x, s]|Empty.elim] (∼bmem)ⁱ := by
  have h₁ : (fun i ↦ ((![⟨x, hx⟩, ⟨s, hs⟩] : Fin 2 → K.Domain w) i : K.Carrier)) = ![x, s] := by
    funext i
    cases i using Fin.cases <;> simp
  have h₂ : (fun x ↦ ((x.elim : K.Domain w) : K.Carrier)) = Empty.elim := Subsingleton.elim _ _
  have := Forces.not_toIntuitionistic_neg (φ := bmem)
    (bv := ![⟨x, hx⟩, ⟨s, hs⟩]) (fv := fun x ↦ x.elim) (w := w)
  rw [h₁, h₂] at this
  exact this h

lemma provable_fefermanProvableᵢ_imp :
    𝗛𝗔 ⊢ (fefermanProvableᵢ τ)ⁱ/[⌜σ 🡒 π⌝] 🡒 (fefermanProvableᵢ τ)ⁱ/[⌜σ⌝] 🡒
      (fefermanProvableᵢ τ)ⁱ/[⌜π⌝] := by
  let ψ : ArithmeticSemisentence 2 :=
    ∃¹ (ballIn #0 (bmem ⇜ ![#0, #2] ⋎ bmem ⇜ ![#0, #3]) ⋏ derFrom π 0)
  have hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ := by simp [ψ, bmem, derFrom]
  have h : 𝗛𝗔 ⊢ ∀¹* ((derFrom (σ 🡒 π) 0 ⋏ derFrom σ 1 : ArithmeticSemisentence 2)ⁱ 🡒 ψⁱ) := by
    apply provable_imp_of_peano hψ
    apply complete 𝗣𝗔 _
    intro (V : Type) _ _
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory V 𝗜𝚺₁ 𝗣𝗔 inferInstance
    have key (s₂ s₁ : V) (d₁ : Derivableᵢ ℒₒᵣ s₁ ((⌜σ⌝ : V) ^🡒 ⌜π⌝))
        (d₂ : Derivableᵢ ℒₒᵣ s₂ (⌜σ⌝ : V)) :
        ∃ u, (∀ x ∈ u, x < s₁ ∧ x ∈ s₁ ∨ x < s₂ ∧ x ∈ s₂) ∧ Derivableᵢ ℒₒᵣ u (⌜π⌝ : V) := by
      use s₁ ∪ s₂
      and_intros
      · intro x hx
        exact (mem_cup_iff.mp hx).imp (fun h ↦ ⟨lt_of_mem h, h⟩) fun h ↦ ⟨lt_of_mem h, h⟩
      · have hf : IsFormulaSetᵢ ℒₒᵣ (s₁ ∪ s₂) := fun a ha ↦
          (mem_cup_iff.mp ha).elim (d₁.isFormulaSetᵢ a) (d₂.isFormulaSetᵢ a)
        apply Derivableᵢ.mp (p := ⌜σ⌝)
        · exact .weakening hf (fun a ha ↦ mem_cup_iff.mpr <| .inl ha) d₁
        · exact .weakening hf (fun a ha ↦ mem_cup_iff.mpr <| .inr ha) d₂
    simpa [models_iff, ψ, bmem, derFrom, allClosure_succ] using key
  apply Theoryᵢ.complete
  intro K hK w v hv h₁ u hu h₂
  rw [forces_subst_quote hv, forces_fefermanProvableᵢ] at h₁
  rw [forces_subst_quote (hu.trans hv), forces_fefermanProvableᵢ] at h₂ ⊢
  obtain ⟨s₁, hs₁, h₁, d₁⟩ := h₁
  obtain ⟨s₂, hs₂, h₂, d₂⟩ := h₂
  have hs₁' := K.domain_antimonotone hu hs₁
  have hq : K.val w ![] Empty.elim (⌜σ 🡒 π⌝ : ClosedSemiterm ℒₒᵣ 0) ∈ K.Domain v :=
    K.domain_antimonotone hv <| val_mem (fun i ↦ i.elim0) (fun x ↦ x.elim) _
  have d₁' := d₁.monotone (Fin.cases hs₁ <| Fin.cases hq fun i ↦ i.elim0) (fun x ↦ x.elim) hu
  obtain ⟨s, hs, hb, d⟩ := (K.sound_theory h hK u).of_allClosure (bv := ![s₁, s₂])
    (Fin.cases hs₁' <| Fin.cases hs₂ fun i ↦ i.elim0) u le_rfl
    ⟨(forces_derFrom (hu.trans hv)).mpr d₁', (forces_derFrom (hu.trans hv)).mpr d₂⟩
  use s, hs
  apply And.intro _ ((forces_derFrom (hu.trans hv)).mp d)
  intro y hy x hx
  have hb' (i : Fin 4) : y ⊩[![x, s, s₁, s₂]|Empty.elim] (bmem ⇜ ![#0, #i])ⁱ ↔
      y ⊩[![x, ![x, s, s₁, s₂] i]|Empty.elim] bmemⁱ := by
    apply (Forces.toIntuitionistic_subst fun j ↦ by cases j using Fin.cases <;> simp).trans
    apply iff_of_eq
    congr 1
    funext j
    cases j using Fin.cases <;> simp
  rcases forces_ballIn.mp hb y hy x hx with h₃ | h₃ | h₃
  · exact .inl h₃
  · exact .inr <| (h₁ y (hy.trans hu) x hx).resolve_left <|
      not_forces_neg_bmem hx (K.domain_antimonotone hy hs₁') ((hb' 2).mp h₃)
  · exact .inr <| (h₂ y hy x hx).resolve_left <|
      not_forces_neg_bmem hx (K.domain_antimonotone hy hs₂) ((hb' 3).mp h₃)

end

/-! ## Presented theories -/

section

open FFL.Entailment HeytingArithmetic ProvabilityAbstraction Theoryᵢ

variable {T : ArithmeticTheoryᵢ} {Γ : Polarity} {k : ℕ} {σ π : Sentenceᵢ ℒₒᵣ}

lemma provable_fefermanProvabilityPredᵢ_imp (τ : ArithmeticSemisentence 1)
    (σ π : Sentenceᵢ ℒₒᵣ) :
    𝗜𝚺₁ ⊢ fefermanProvabilityPredᵢ τ (σ 🡒 π) 🡒 fefermanProvabilityPredᵢ τ σ 🡒
      fefermanProvabilityPredᵢ τ π :=
  complete 𝗜𝚺₁ _ fun (V : Type) _ _ ↦ by
    simpa [models_iff] using fun h₁ h₂ ↦ FefermanProvableᵢ.mp (V := V) (τ := τ) h₁ h₂

@[grind =]
lemma fefermanProvableᵢ_formula_iff [T.Presentation Γ k] :
    FefermanProvableᵢ (Presentation.formula T).val (⌜σ⌝ : ℕ) ↔ T ⊢ σ := by
  have h : ({π | ℕ ⊧/![⌜π⌝] (Presentation.formula T).val} : ArithmeticTheoryᵢ) = T :=
    Set.ext Presentation.mem_iff
  rw [FefermanProvableᵢ.standard_iff, h]

/-- The provability predicate given by the presentation `τ` of `T`. -/
noncomputable def fefermanProvability (τ : T.Presentation Γ k) : Provabilityᵢ 𝗛𝗔 T where
  prov := (fefermanProvableᵢ (Presentation.formula T).val)ⁱ

@[grind =]
lemma fefermanProvability_apply (τ : T.Presentation Γ k) :
    fefermanProvability τ σ = (fefermanProvabilityPredᵢ (Presentation.formula T).val σ)ⁱ :=
  (Semiformula.toIntuitionistic_rew _ _).symm

instance (τ : T.Presentation Γ k) : (fefermanProvability τ).HBL2 :=
  ⟨provable_fefermanProvableᵢ_imp⟩

/-! ## Theories with a `𝚺ᴬ₁`-presentation -/

variable (T σ) in
@[simp, grind .]
lemma hierarchy_fefermanProvabilityPredᵢ [T.Presentation 𝚺 1] :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (fefermanProvabilityPredᵢ (Presentation.formula T).val σ) := by
  simp [hierarchy_fefermanProvableᵢ (Presentation.formula T).sigma_prop]

lemma provable_fefermanProvabilityPredᵢ [T.Presentation 𝚺 1] (h : T ⊢ σ) :
    𝗜𝚺₁ ⊢ fefermanProvabilityPredᵢ (Presentation.formula T).val σ :=
  sigma_one_completeness (hierarchy_fefermanProvabilityPredᵢ T σ) <| by
    simpa [models_iff] using fefermanProvableᵢ_formula_iff.mpr h

instance (τ : T.Presentation 𝚺 1) : (fefermanProvability τ).HBL1 where
  D1 {σ} h := by
    rw [fefermanProvability_apply]
    apply provable_of_models_sigma1 (hierarchy_fefermanProvabilityPredᵢ T σ)
    simpa [models_iff] using fefermanProvableᵢ_formula_iff.mpr h

variable (T) in
/-- The provability predicate given by the `𝚺ᴬ₁`-presentation of `T`. -/
noncomputable abbrev _root_.FFL.FirstOrder.Theoryᵢ.standardProvability [τ : T.Presentation 𝚺 1] :
    Provabilityᵢ 𝗛𝗔 T := fefermanProvability τ

instance : 𝗛𝗔.standardProvability.Reflection where
  refl {σ} h := by
    rw [standardProvability, fefermanProvability_apply] at h
    apply fefermanProvableᵢ_formula_iff.mp
    simpa [models_iff] using models_of_provable_toIntuitionistic h

instance : 𝗛𝗔.standardProvability.MarkovRule where
  MR {σ} h := by
    rw [standardProvability, fefermanProvability_apply] at h ⊢
    exact provable_of_provable_dneg (k := 0) (hierarchy_fefermanProvabilityPredᵢ 𝗛𝗔 σ) h

end

end FFL.FirstOrder.Arithmetic.Bootstrapping
