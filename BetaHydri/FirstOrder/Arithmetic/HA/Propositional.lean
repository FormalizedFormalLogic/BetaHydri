module

public import BetaHydri.FirstOrder.Arithmetic.HA.Kripke.Leaves
public import BetaHydri.FirstOrder.Incompleteness.ProvabilityAbstraction.ExactHeight
public import BetaHydri.FirstOrder.Kripke.Soundness
public import BetaHydri.Propositional.Kripke.Completeness
public import BetaHydri.Propositional.Kripke.Interpret
public import BetaHydri.ProvabilityLogic.Arithmetic.UniformSolovaySentences

/-!
# The propositional logic of `𝗛𝗔`

A propositional formula is provable in intuitionistic propositional logic if and only if `𝗛𝗔`
proves its interpretation under every realization (de Jongh's theorem). So the
propositional logic of `𝗛𝗔` is intuitionistic propositional logic. Over countably many variables a
single realization does this for all formulas at once.

- [AB05]
- [Tro73]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open FFL.Entailment ProvabilityAbstraction Bootstrapping.UniformSolovaySentences
open Propositional (Hilbert Realization)
open Propositional.Kripke (WithLeaves)
open Propositional.Kripke.WithLeaves Propositional.Kripke.Model Propositional.Kripke.Model.World
open Kripke.Structure Kripke.Structure.ofLeaves
open scoped FFL.FirstOrder.KripkeStructure

section

variable {P : Type*} [Finite P] (A : P → Sentenceᵢ ℒₒᵣ)

/-- The disjunction over the worlds `x ∈ S` of the conjunction of the negations of `A y` for the
leaves `leaf y` which are not accessible from `x` along `R`. -/
noncomputable def upperSetSentence (R : P → P → Prop) (S : Set (WithLeaves P)) : Sentenceᵢ ℒₒᵣ :=
  ⩖ x ∈ S.toFinite.toFinset,
    ⩕ y ∈ {y | ¬WithLeaves.Rel R x (WithLeaves.leaf y)}.toFinite.toFinset, ∼A y

variable {A} [Nonempty P] {R : P → P → Prop} [Std.Refl R] [IsTrans P R] {M : P → Type*}
  [∀ x, ORingStructure (M x)] [∀ x, (M x)↓[ℒₒᵣ] ⊧* 𝗥₀]

lemma forces_upperSetSentence_iff
    (hA : ∀ x y, WithLeaves.leaf y ⊩[ofLeaves R M] A x ↔ x = y) {S : Set (WithLeaves P)}
    (hS : ∀ {x y}, WithLeaves.Rel R x y → x ∈ S → y ∈ S)
    (hS' : ∀ x, (∀ y, R x y → x = y) → WithLeaves.leaf x ∈ S → WithLeaves.world x ∈ S)
    {z : (ofLeaves R M).World} :
    z ⊩ (upperSetSentence A R S) ↔ z ∈ S := by
  have hneg : ∀ y, z ⊩ ∼A y ↔ ¬WithLeaves.Rel R z (WithLeaves.leaf y) := by
    intro y
    rw [Forces.not]
    constructor
    · intro h
      by_contra hy
      exact h _ hy ((hA y y).mpr rfl)
    · intro hy z' hz hA'
      obtain ⟨x, hx⟩ : ∃ x, WithLeaves.Rel R z' (WithLeaves.leaf x) := by
        cases z' with
        | world x => exact ⟨x, Std.Refl.refl x⟩
        | leaf x => exact ⟨x, rfl⟩
      obtain rfl := (hA y x).mp <|
        Forces.monotone (K := ofLeaves R M) (fun i ↦ i.elim0) (fun i ↦ i.elim) hA' hx
      exact hy (IsTrans.trans _ _ _ hz hx)
  simp only [upperSetSentence, Forces.disj', Forces.conj', Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq, hneg, not_imp_not]
  exact exists_mem_forall_rel_leaf_iff hS hS'

omit [Finite P] in
lemma forces_exs_not_not_iff_mem {c : WithLeaves P → ℕ} (hc : Function.Injective c)
    {S : Set (WithLeaves P)} (hS : ∀ {x y}, WithLeaves.Rel R x y → x ∈ S → y ∈ S)
    (hS' : ∀ x, (∀ y, R x y → x = y) → WithLeaves.leaf x ∈ S → WithLeaves.world x ∈ S)
    {δ : ArithmeticSemisentence 1}
    (hδ : ∀ x (b : M x), (M x) ⊧/![b] δ ↔
      ∃ z ∈ S, WithLeaves.Rel R z (WithLeaves.leaf x) ∧ b = ORingStructure.numeral (c z))
    {w : (ofLeaves R M).World} :
    w ⊩ (∃¹ ∼∼δⁱ) ↔ w ∈ S := by
  have hleaf : ∀ x (b : (ofLeaves R M).Carrier),
      WithLeaves.leaf x ⊩[ofLeaves R M][![b]|Empty.elim] δⁱ ↔ (M x) ⊧/![b x] δ := by
    intro x b
    rw [forces_leaf_iff, Semiformula.eval_toClassical_toIntuitionistic]
    simp [Matrix.constant_eq_singleton, Empty.eq_elim]
  suffices w ⊩ (∃¹ ∼∼δⁱ) ↔ ∃ z ∈ S, ∀ y, WithLeaves.Rel R w (WithLeaves.leaf y) →
      WithLeaves.Rel R z (WithLeaves.leaf y) by
    rw [this]
    exact exists_mem_forall_rel_leaf_iff hS hS'
  cases w with
  | world x =>
    have h₁ : WithLeaves.world x ⊩[ofLeaves R M] (∃¹ ∼∼δⁱ) ↔
        ∃ n : ℕ, ∀ y, R x y → (M y) ⊧/![ORingStructure.numeral n] δ := by
      simp only [Kripke.Structure.Forces.ex, forces_not_not_iff_forall_leaf, hleaf]
      exact Set.exists_range_iff
    simp only [h₁, hδ, numeral_inj_iff, WithLeaves.rel_world_leaf]
    constructor
    · rintro ⟨n, h⟩
      obtain ⟨z, hz, -, rfl⟩ := h x (Std.Refl.refl x)
      use z, hz
      intro y hy
      obtain ⟨z', -, hz', e⟩ := h y hy
      exact hc e ▸ hz'
    · rintro ⟨z, hz, h⟩
      exact ⟨c z, fun y hy ↦ ⟨z, hz, h y hy, rfl⟩⟩
  | leaf x =>
    have h₁ : WithLeaves.leaf x ⊩[ofLeaves R M] (∃¹ ∼∼δⁱ) ↔ ∃ b : M x, (M x) ⊧/![b] δ := by
      simp only [Kripke.Structure.Forces.ex, forces_not_not_iff_forall_leaf, hleaf]
      constructor
      · rintro ⟨b, -, h⟩
        exact ⟨b x, h x rfl⟩
      · rintro ⟨b, h⟩
        have : ∀ y, Nonempty (M y) := fun _ ↦ ⟨0⟩
        obtain ⟨d, rfl⟩ := Function.surjective_eval (β := M) x b
        use d, trivial
        rintro y rfl
        exact h
    simp only [h₁, hδ, WithLeaves.rel_leaf_leaf, forall_eq']
    constructor
    · rintro ⟨_, z, hz, hzx, -⟩
      exact ⟨z, hz, hzx⟩
    · rintro ⟨z, hz, hzx⟩
      exact ⟨_, z, hz, hzx, rfl⟩

end

/-- Realizations by arithmetic sentences jointly embed intuitionistic propositional logic
faithfully into `𝗛𝗔`: a formula is provable in the logic if and only if `𝗛𝗔` proves its
interpretation under every realization.

- [AB05]
- [Tro73] -/
theorem forall_provable_interpret_iff {α : Type*} {A : Propositional.Formula α} :
    (∀ f : Realization α ℒₒᵣ, 𝗛𝗔 ⊢ A.interpret f) ↔ (Hilbert.Int : Hilbert α) ⊢ A := by
  classical
  constructor
  · intro h
    by_contra hA
    rw [Propositional.Hilbert.Int.provable_iff_forall_finite_kripke] at hA
    push Not at hA
    obtain ⟨κ, N, _, _, hN⟩ := hA
    obtain ⟨x₀, hx₀⟩ := not_forall.mp hN
    have : Nonempty N.World := ⟨x₀⟩
    obtain ⟨i, hi⟩ := exists_injective_nat N.World
    choose M _ hPA hM using fun x ↦ exists_model_exactHeight_iff.{0} 𝗣𝗔 (i x)
    have : ∀ x, (M x)↓[ℒₒᵣ] ⊧* 𝗣𝗔 := hPA
    have hAx : ∀ x y, WithLeaves.leaf y ⊩[ofLeaves N.Rel M]
        (𝗣𝗔.standardProvability.exactHeight (i x))ⁱ ↔ x = y := by
      intro x y
      rw [forces_leaf_iff, Semiformula.eval_toClassical_toIntuitionistic]
      simpa [models_iff, Matrix.empty_eq, Empty.eq_elim, hi.eq_iff] using hM y (i x)
    choose m hm hmax using exists_rel_isMaximal (M := N)
    let f : Realization α ℒₒᵣ := ⟨fun a ↦
      upperSetSentence (fun x ↦ (𝗣𝗔.standardProvability.exactHeight (i x))ⁱ) N.Rel
        {z | (N.addLeaves m hm) z a}⟩
    have hf : ∀ a (z : (ofLeaves N.Rel M).World), z ⊩ f.val a ↔
        (N.addLeaves m hm) z a := by
      intro a z
      apply forces_upperSetSentence_iff hAx
      · intro x y Rxy hx
        exact (N.addLeaves m hm).val_persistent Rxy hx
      · intro x hx ha
        simpa [← hx _ (hm x)] using ha
    have hK := (forces_interpret_iff (N := N.addLeaves m hm) (fun _ _ ↦ Iff.rfl)
      fun a _ ↦ hf a).mp <|
      sound_theory (h f) (models_ofLeaves (R := N.Rel) (M := M)) (WithLeaves.world x₀)
    exact hx₀ <| (forces_addLeaves_world hmax).mp hK
  · intro h f
    exact Propositional.Hilbert.Int.provable_interpret h

/-- de Jongh's theorem. -/
alias deJongh := forall_provable_interpret_iff

section

variable {α : Type*} [Encodable α]

/-- The formula saying that `atomDef 𝗣𝗔` holds of the pair of the code of `a` and `v`. -/
noncomputable def uniformRealizationWitness (a : α) : ArithmeticSemisentence 1 :=
  “v. ∃ u, !pairDef u ↑(Encodable.encode a) v ∧ !(atomDef 𝗣𝗔) u”

/-- A realization which refutes in `𝗛𝗔` every formula unprovable in intuitionistic propositional
logic. -/
noncomputable def uniformRealization : Realization α ℒₒᵣ :=
  ⟨fun a ↦ ∃¹ ∼∼(uniformRealizationWitness a)ⁱ⟩

/-- A single realization by arithmetic sentences embeds intuitionistic propositional logic
faithfully into `𝗛𝗔`.

- [AB05] -/
theorem provable_interpret_uniformRealization_iff {A : Propositional.Formula α} :
    𝗛𝗔 ⊢ A.interpret uniformRealization ↔ (Hilbert.Int : Hilbert α) ⊢ A := by
  classical
  apply Iff.intro (mpr := Propositional.Hilbert.Int.provable_interpret)
  intro h
  by_contra hA
  rw [Propositional.Hilbert.Int.provable_iff_forall_finite_kripke] at hA
  push Not at hA
  obtain ⟨κ, N, _, _, hN⟩ := hA
  obtain ⟨x₀, hx₀⟩ := not_forall.mp hN
  have : Nonempty N.World := ⟨x₀⟩
  choose m hm hmax using exists_rel_isMaximal (M := N)
  let V := N.addLeaves m hm
  obtain ⟨c, hc⟩ := exists_injective_nat (WithLeaves N.World)
  have hatoms : {a : α | Propositional.Formula.atom a ∈ A.subformulas}.Finite :=
    A.subformulas.finite_toSet.preimage fun _ _ _ _ h ↦ Propositional.Formula.atom.inj h
  have hfin : ∀ y, {k | ∃ a, Propositional.Formula.atom a ∈ A.subformulas ∧ ∃ z, V z a ∧
      WithLeaves.Rel N.Rel z (WithLeaves.leaf y) ∧ ⟪Encodable.encode a, c z⟫ = k}.Finite := by
    intro y
    apply (hatoms.image2 (fun a z ↦ ⟪Encodable.encode a, c z⟫) Set.finite_univ).subset
    rintro k ⟨a, ha, z, -, -, rfl⟩
    exact Set.mem_image2_of_mem ha (Set.mem_univ z)
  choose M _ hPA hM using fun y ↦ exists_model_atomDef_iff.{0} 𝗣𝗔 (hfin y).toFinset
  have : ∀ y, (M y)↓[ℒₒᵣ] ⊧* 𝗣𝗔 := hPA
  have : ∀ y, (M y)↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := fun y ↦ models_of_subtheory (U := 𝗣𝗔) inferInstance
  have hD : ∀ a, Propositional.Formula.atom a ∈ A.subformulas → ∀ y (b : M y),
      (M y) ⊧/![b] (uniformRealizationWitness a) ↔ ∃ z ∈ {z | V z a},
        WithLeaves.Rel N.Rel z (WithLeaves.leaf y) ∧ b = ORingStructure.numeral (c z) := by
    intro a ha y b
    have e : (M y) ⊧/![b] (uniformRealizationWitness a) ↔
        (M y) ⊧/![⟪(Encodable.encode a : M y), b⟫] (atomDef 𝗣𝗔) := by
      simp [uniformRealizationWitness, Arithmetic.numeral_eq_natCast]
    simp only [e, hM, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Arithmetic.numeral_eq_natCast]
    constructor
    · rintro ⟨_, ⟨a', -, z, hz, hzy, rfl⟩, h⟩
      rw [nat_cast_pair, pair_ext_iff, Nat.cast_inj, Encodable.encode_inj] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨z, hz, hzy, rfl⟩
    · rintro ⟨z, hz, hzy, rfl⟩
      exact ⟨_, ⟨a, ha, z, hz, hzy, rfl⟩, by rw [nat_cast_pair]⟩
  have hf : ∀ a, Propositional.Formula.atom a ∈ A.subformulas →
      ∀ w : (ofLeaves N.Rel M).World, w ⊩ uniformRealization.val a ↔ V w a := by
    intro a ha w
    apply forces_exs_not_not_iff_mem hc (S := {z | V z a}) (hδ := hD a ha)
    · intro x y Rxy hx
      exact V.val_persistent Rxy hx
    · intro x hx hxa
      simpa [V, ← hx _ (hm x)] using hxa
  have hK := (forces_interpret_iff (N := V) (fun _ _ ↦ Iff.rfl) hf).mp <|
    sound_theory h (models_ofLeaves (R := N.Rel) (M := M)) (WithLeaves.world x₀)
  exact hx₀ <| (forces_addLeaves_world hmax).mp hK

end

theorem exists_forall_provable_interpret_iff (α : Type*) [Countable α] :
    ∃ f : Realization α ℒₒᵣ, ∀ A : Propositional.Formula α,
      𝗛𝗔 ⊢ A.interpret f ↔ (Hilbert.Int : Hilbert α) ⊢ A := by
  have := Encodable.ofCountable α
  exact ⟨uniformRealization, fun _ ↦ provable_interpret_uniformRealization_iff⟩

end FFL.FirstOrder.Arithmetic.HeytingArithmetic

end
