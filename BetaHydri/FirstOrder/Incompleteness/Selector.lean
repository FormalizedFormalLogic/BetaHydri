module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.DerivabilityCondition.D1
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.FixedPoint
public import Foundation.FirstOrder.Arithmetic.R0.Basic
public import Foundation.Meta.ClProver

/-!
# A selector formula

A `Σ₁` formula `T.selector` which, provably, holds of at most one number, and which can hold of any
prescribed number in a model of `T`.

- [Tro73]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open FFL.Entailment Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable (T : ArithmeticTheory) [T.Presentation 𝚺 1]

/-- `q` is a proof in `T` of the negation of the instance of the formula coded by `p` at the numeral
of `v`. -/
def IsRefutationAt (p q v : V) : Prop := Proof T q (neg ℒₒᵣ (substNumeral p v))

/-- `v` is the argument of the least refutation of an instance of the formula coded by `p`, where
refutations are ordered by the pairs of the proof and the argument. -/
def IsLeastRefuted (p v : V) : Prop :=
  ∃ q, IsRefutationAt T p q v ∧ ∀ w < ⟪q, v⟫, ¬IsRefutationAt T p (π₁ w) (π₂ w)

noncomputable def isLeastRefutedDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “p v. ∃ q, (∃ n, !ssnum n p v ∧ ∃ m, !(negGraph ℒₒᵣ) m n ∧ !(proof T).sigma q m) ∧
    ∃ w, !pairDef w q v ∧ ∀ w' < w, ∃ q', !pi₁Def q' w' ∧ ∃ u, !pi₂Def u w' ∧
      ∃ n, !ssnum n p u ∧ ∃ m, !(negGraph ℒₒᵣ) m n ∧ ¬!(proof T).pi q' m”

instance isLeastRefuted_defined :
    𝚺ᴬ₁-Relation[V] IsLeastRefuted T via isLeastRefutedDef T := .mk fun v ↦ by
  simp [isLeastRefutedDef, IsLeastRefuted, IsRefutationAt]

instance isLeastRefuted_definable : 𝚺ᴬ₁-Relation[V] IsLeastRefuted T :=
  (isLeastRefuted_defined T).to_definable

variable {T} in
lemma IsLeastRefuted.unique {p u v : V} (hu : IsLeastRefuted T p u) (hv : IsLeastRefuted T p v) :
    u = v := by
  obtain ⟨q, hq, hqmin⟩ := hu
  obtain ⟨r, hr, hrmin⟩ := hv
  rcases lt_trichotomy ⟪q, u⟫ ⟪r, v⟫ with h | h | h
  · exact absurd (by simpa using hq) (hrmin _ h)
  · exact (pair_ext_iff.mp h).2
  · exact absurd (by simpa using hr) (hqmin _ h)

noncomputable def selectorFixedpoint : ArithmeticSemisentence 1 :=
  parameterizedFixedpoint (isLeastRefutedDef T).val

/-- The formula saying that the argument is that of the least refutation in `T` of an instance of
this very formula. It is a selector: it holds of at most one number, and `T` refutes none of its
instances. -/
noncomputable def _root_.FFL.FirstOrder.Theory.selector : ArithmeticSemisentence 1 :=
  (isLeastRefutedDef T).val/[⌜selectorFixedpoint T⌝, #0]

@[simp]
lemma _root_.FFL.FirstOrder.Theory.selector_hierarchy : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 T.selector := by
  simp [Theory.selector]

private lemma eval_selector (v : V) :
    V ⊧/![v] T.selector ↔ IsLeastRefuted T (⌜selectorFixedpoint T⌝ : V) v := by
  simp [Theory.selector]

private lemma provable_selectorFixedpoint_iff :
    𝗜𝚺₁ ⊢ ∀¹ (selectorFixedpoint T 🡘 T.selector) :=
  parameterized_diagonal₁ (T := 𝗜𝚺₁) (isLeastRefutedDef T).val

variable {T} in
lemma eq_of_eval_selector {u v : V} (hu : V ⊧/![u] T.selector) (hv : V ⊧/![v] T.selector) :
    u = v :=
  ((eval_selector T u).mp hu).unique ((eval_selector T v).mp hv)

variable [𝗜𝚺₁ ⪯ T]

private lemma provable_selectorFixedpoint_iff_selector (n : ℕ) :
    T ⊢ (selectorFixedpoint T)/[↑n] 🡘 T.selector/[↑n] := by
  apply WeakerThan.pbl (𝓢 := 𝗜𝚺₁)
  apply complete.{0}
  intro M _ _
  have := models_iff.mp <|
    consequence_iff.mp (Theory.Proof.sound (provable_selectorFixedpoint_iff T)) M inferInstance
  simp only [Semiformula.eval_all, LogicalConnective.HomClass.map_iff] at this
  simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton] using this n

theorem unprovable_neg_selector [Entailment.Consistent T] (n : ℕ) : T ⊬ ∼T.selector/[↑n] := by
  classical
  by_contra h
  have hcode : ∀ u : ℕ, neg ℒₒᵣ (substNumeral (⌜selectorFixedpoint T⌝ : ℕ) u) =
      (⌜(∼(selectorFixedpoint T)/[↑u] : ArithmeticSentence)⌝ : ℕ) := by
    intro u
    have e : substNumeral (⌜selectorFixedpoint T⌝ : ℕ) u =
        ⌜((selectorFixedpoint T)/[↑u] : ArithmeticSentence)⌝ := by
      simpa [substNumeral, substNumerals, Matrix.fun_eq_vec_one]
        using substNumerals_app_quote (V := ℕ) (selectorFixedpoint T) ![u]
    rw [e]
    simp [Sentence.quote_def, FirstOrder.Semiformula.quote_def]
  have hex : ∃ w : ℕ, IsRefutationAt T (⌜selectorFixedpoint T⌝ : ℕ) (π₁ w) (π₂ w) := by
    have h₁ : T ⊢ ∼(selectorFixedpoint T)/[↑n] := by
      have h₂ := provable_selectorFixedpoint_iff_selector T n
      cl_prover [h, h₂]
    obtain ⟨d, hd⟩ := (provable_iff_provable (T := T)).mpr h₁
    use ⟪d, n⟫
    simpa [IsRefutationAt, hcode] using hd
  have hw := Nat.find_spec hex
  have hsel : IsLeastRefuted T (⌜selectorFixedpoint T⌝ : ℕ) (π₂ (Nat.find hex)) :=
    ⟨π₁ (Nat.find hex), hw, fun w hlt ↦ Nat.find_min hex (by simpa using hlt)⟩
  have hpos : T ⊢ T.selector/[↑(π₂ (Nat.find hex))] := by
    apply sigma_one_completeness (by simp)
    simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton,
      numeral_eq_natCast] using (eval_selector T _).mpr hsel
  have hneg : T ⊢ ∼T.selector/[↑(π₂ (Nat.find hex))] := by
    have h₁ : T ⊢ ∼(selectorFixedpoint T)/[↑(π₂ (Nat.find hex))] := by
      apply (provable_iff_provable (T := T)).mp
      exact ⟨π₁ (Nat.find hex), by simpa [IsRefutationAt, hcode] using hw⟩
    have h₂ := provable_selectorFixedpoint_iff_selector T (π₂ (Nat.find hex))
    cl_prover [h₁, h₂]
  apply Entailment.consistent_iff_unprovable_bot.mp (inferInstance : Entailment.Consistent T)
  cl_prover [hpos, hneg]

/-- For every `n`, there is a model of `T` in which `T.selector` holds of `n` and of nothing else.

- [Tro73] -/
theorem exists_model_selector_iff [Entailment.Consistent T] (n : ℕ) :
    ∃ (M : Type*) (_ : ORingStructure M), M↓[ℒₒᵣ] ⊧* T ∧
      ∀ m : ℕ, M↓[ℒₒᵣ] ⊧ T.selector/[↑m] ↔ m = n := by
  have : 𝗘𝗤 ℒₒᵣ ⪯ T := WeakerThan.trans (𝓣 := 𝗜𝚺₁) inferInstance inferInstance
  have h : ∃ (M : Type _) (_ : ORingStructure M), M↓[ℒₒᵣ] ⊧* T ∧ M↓[ℒₒᵣ] ⊧ T.selector/[↑n] := by
    by_contra! h
    apply unprovable_neg_selector T n
    apply complete
    intro M _ hM
    simpa using h M inferInstance hM
  obtain ⟨M, _, hM, hn⟩ := h
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (U := T) hM
  use M, inferInstance, hM
  intro m
  constructor
  · intro hm
    have e : ∀ k : ℕ, M↓[ℒₒᵣ] ⊧ T.selector/[↑k] ↔ M ⊧/![(k : M)] T.selector := by
      intro k
      simp [models_iff, Semiformula.eval_substs, numeral_eq_natCast]
    exact Nat.cast_injective <| eq_of_eval_selector ((e m).mp hm) ((e n).mp hn)
  · rintro rfl
    exact hn

end FFL.FirstOrder.Arithmetic.Bootstrapping

end
