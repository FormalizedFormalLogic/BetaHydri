module

public import BetaHydri.FirstOrder.Arithmetic.HA.Kripke.KleeneApplication
public import BetaHydri.FirstOrder.Arithmetic.HA.Slash

/-!
# Realizability by numbers in `𝗛𝗔`

The translation common to Kleene realizability and `𝐪`-realizability, which differ only at
implications, and its soundness for `𝗛𝗔` together with realized sentences.

- [TvD88]
-/

@[expose] public section

namespace FFL.FirstOrder

open Arithmetic Bootstrapping Semiformulaᵢ Rewriting LawfulSyntacticRewriting
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.KripkeStructure

/-! ## The translation -/

namespace Semiformulaᵢ

variable {ξ ξ₁ ξ₂ : Type*} {n n₁ n₂ : ℕ}

/-- The formula `x 𝐫 φ`, or `x 𝐪 φ` if `q` is `true`, which says that the number `x` realizes `φ`;
here `x` is the variable `#0`.

- [TvD88] -/
noncomputable def realizer (q : Bool) :
    {n : ℕ} → Semiformulaᵢ ℒₒᵣ ξ n → Semiformulaᵢ ℒₒᵣ ξ (n + 1)
  | _, .rel r v => .rel r fun i ↦ Rew.bShift (v i)
  | _, ⊥ => ⊥
  | _, φ ⋏ ψ => ∃¹ ∃¹ (Rew.embSubsts ![#2, #1, #0] ▹ pairDef.valⁱ ⋏
      (realizer q φ ⇜ (#1 :> fun i ↦ #(i.succ.succ.succ)) ⋏
        realizer q ψ ⇜ (#0 :> fun i ↦ #(i.succ.succ.succ))))
  | _, φ ⋎ ψ => ∃¹ ∃¹ (Rew.embSubsts ![#2, #1, #0] ▹ pairDef.valⁱ ⋏
      ((Rew.embSubsts ![#1] ▹ (“z. z = 0” : ArithmeticSemisentence 1)ⁱ ⋏
          realizer q φ ⇜ (#0 :> fun i ↦ #(i.succ.succ.succ))) ⋎
        (Rew.embSubsts ![#1] ▹ (“z. ¬z = 0” : ArithmeticSemisentence 1)ⁱ ⋏
          realizer q ψ ⇜ (#0 :> fun i ↦ #(i.succ.succ.succ)))))
  | _, φ 🡒 ψ =>
      let χ := ∀¹ (realizer q φ ⇜ (#0 :> fun i ↦ #(i.succ.succ)) 🡒
        ∃¹ (Rew.embSubsts ![#2, #1, #0] ▹ kleeneApp.valⁱ ⋏
          realizer q ψ ⇜ (#0 :> fun i ↦ #(i.succ.succ.succ))))
      if q then χ ⋏ Rew.bShift ▹ (φ 🡒 ψ) else χ
  | _, ∀¹ φ => ∀¹ ∃¹ (Rew.embSubsts ![#2, #1, #0] ▹ kleeneApp.valⁱ ⋏
      realizer q φ ⇜ (#0 :> #1 :> fun i ↦ #(i.succ.succ.succ)))
  | _, ∃¹ φ => ∃¹ ∃¹ (Rew.embSubsts ![#2, #1, #0] ▹ pairDef.valⁱ ⋏
      realizer q φ ⇜ (#0 :> #1 :> fun i ↦ #(i.succ.succ.succ)))

variable {q : Bool}

section rew

variable {k : ℕ} (ω : Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂)

private lemma q_q_bvar_one : ω.q.q #1 = #1 := by
  change ω.q.q #(Fin.succ 0) = _
  rw [Rew.q_bvar_succ, Rew.q_bvar_zero]
  rfl

private lemma q_q_q_bvar_two : ω.q.q.q #2 = #2 := by
  change ω.q.q.q #(Fin.succ 1) = _
  rw [Rew.q_bvar_succ, q_q_bvar_one]
  simp

private lemma subst_bShift (w : Fin (n + 1) → Semiterm ℒₒᵣ ξ k) (t : Semiterm ℒₒᵣ ξ n) :
    Rew.subst w (Rew.bShift t) = Rew.subst (fun i ↦ w i.succ) t := by
  rw [← Rew.comp_app]
  congr 1
  ext x <;> simp [Rew.comp_app]

private lemma subst_succ_succ (t : Semiterm ℒₒᵣ ξ n) :
    Rew.subst (fun i ↦ #i.succ.succ) t = Rew.bShift (Rew.bShift t) := by
  rw [← Rew.comp_app]
  congr 1
  ext x <;> simp [Rew.comp_app]

private lemma subst_succ_succ_succ (t : Semiterm ℒₒᵣ ξ n) :
    Rew.subst (fun i ↦ #i.succ.succ.succ) t = Rew.bShift (Rew.bShift (Rew.bShift t)) := by
  rw [← subst_succ_succ, ← Rew.comp_app]
  congr 1
  ext x <;> simp [Rew.comp_app]

private lemma rew_embSubsts (χ : Semisentenceᵢ ℒₒᵣ k) {w : Fin k → Semiterm ℒₒᵣ ξ₁ n₁}
    {w' : Fin k → Semiterm ℒₒᵣ ξ₂ n₂} (h : ∀ i, ω (w i) = w' i) :
    ω ▹ (Rew.embSubsts w ▹ χ) = Rew.embSubsts w' ▹ χ := by
  rw [← TransitiveRewriting.comp_app]
  congr 2
  ext x
  · simp [Rew.comp_app, h]
  · exact x.elim

private lemma rew_subst {m₁ m₂ : ℕ} {χ : Semiformulaᵢ ℒₒᵣ ξ₁ m₁} {ω' : Rew ℒₒᵣ ξ₁ m₁ ξ₂ m₂}
    {w : Fin m₁ → Semiterm ℒₒᵣ ξ₁ n₁} {w' : Fin m₂ → Semiterm ℒₒᵣ ξ₂ n₂}
    (h : ∀ i, ω (w i) = Rew.subst w' (ω' #i)) (h' : ∀ i, ω &i = Rew.subst w' (ω' &i)) :
    ω ▹ (χ ⇜ w) = (ω' ▹ χ) ⇜ w' := by
  rw [Rewriting.subst, Rewriting.subst, ← TransitiveRewriting.comp_app,
    ← TransitiveRewriting.comp_app]
  congr 2
  ext x
  · simp [Rew.comp_app, h]
  · simp [Rew.comp_app, h']

@[simp]
lemma realizer_rew (φ : Semiformulaᵢ ℒₒᵣ ξ₁ n₁) :
    realizer q (ω ▹ φ) = ω.q ▹ realizer q φ := by
  induction φ using Semiformulaᵢ.rec' generalizing n₂ with
  | hRel r v => simp [realizer, rew_rel]
  | hFalsum => simp [realizer]
  | hAnd φ ψ ihφ ihψ =>
    simp only [realizer, LogicalConnective.HomClass.map_and, Rewriting.app_exs, ihφ, ihψ]
    rw [rew_embSubsts, rew_subst, rew_subst]
    all_goals simp [Fin.forall_fin_succ, subst_bShift, subst_succ_succ_succ, q_q_bvar_one,
      q_q_q_bvar_two]
  | hOr φ ψ ihφ ihψ =>
    simp only [realizer, LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_or,
      Rewriting.app_exs, ihφ, ihψ]
    rw [rew_embSubsts, rew_embSubsts, rew_embSubsts, rew_subst, rew_subst]
    all_goals simp [Fin.forall_fin_succ, subst_bShift, subst_succ_succ_succ, q_q_bvar_one,
      q_q_q_bvar_two]
  | hImp φ ψ ihφ ihψ =>
    have h : ω.q ▹ Rew.bShift ▹ (φ 🡒 ψ) = Rew.bShift ▹ ω ▹ (φ 🡒 ψ) := by
      rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]
    cases q
    · simp only [realizer, LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_imply,
        Rewriting.app_exs, Rewriting.app_all, ihφ, ihψ, Bool.false_eq_true, ite_false]
      rw [rew_embSubsts, rew_subst, rew_subst]
      all_goals simp [Fin.forall_fin_succ, subst_bShift, subst_succ_succ, subst_succ_succ_succ,
        q_q_bvar_one, q_q_q_bvar_two]
    · simp only [realizer, LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_imply,
        Rewriting.app_exs, Rewriting.app_all, ihφ, ihψ, ite_true] at h ⊢
      rw [rew_embSubsts, rew_subst, rew_subst, h]
      all_goals simp [Fin.forall_fin_succ, subst_bShift, subst_succ_succ, subst_succ_succ_succ,
        q_q_bvar_one, q_q_q_bvar_two]
  | hAll φ ih =>
    simp only [realizer, LogicalConnective.HomClass.map_and, Rewriting.app_exs, Rewriting.app_all,
      ih]
    rw [rew_embSubsts, rew_subst]
    all_goals simp [Fin.forall_fin_succ, subst_bShift, subst_succ_succ_succ, q_q_bvar_one,
      q_q_q_bvar_two]
  | hExs φ ih =>
    simp only [realizer, LogicalConnective.HomClass.map_and, Rewriting.app_exs, ih]
    rw [rew_embSubsts, rew_subst]
    all_goals simp [Fin.forall_fin_succ, subst_bShift, subst_succ_succ_succ, q_q_bvar_one,
      q_q_q_bvar_two]

end rew

end Semiformulaᵢ

/-! ## Realizers at the worlds of a Kripke model -/

namespace Kripke.Structure

variable {K : Kripke.Structure ℒₒᵣ} {ξ : Type*} {n : ℕ} {q : Bool} {x y : K.World}
  {bv : Fin n → K.Carrier} {fv : ξ → K.Carrier} {a b c d u v w z : K.Carrier}

lemma forces_holds {k : ℕ} {χ : ArithmeticSemisentence k} {t : Fin k → Semiterm ℒₒᵣ ξ n}
    {bv' : Fin k → K.Carrier} (ht : ∀ i, K.Stable x bv fv (t i))
    (h : ∀ i, K.val x bv fv (t i) = bv' i) (hm : ∀ i, bv' i ∈ K.Domain x) :
    x ⊩[bv|fv] (Rew.embSubsts t ▹ χⁱ) ↔ K.Holds x χ bv' := by
  apply (Forces.rew (fun i ↦ by simpa using ht i) fun i ↦ i.elim).trans
  rw [Holds, and_iff_right hm]
  apply iff_of_eq
  congr 1
  · funext i
    simpa using h i
  · exact Subsingleton.elim _ _

private lemma forces_isPair (ha : a ∈ K.Domain x) (hb : b ∈ K.Domain x) (hu : u ∈ K.Domain x) :
    x ⊩[b :> a :> u :> bv|fv] (Rew.embSubsts ![#2, #1, #0] ▹ pairDef.valⁱ) ↔ K.IsPair x u a b :=
  forces_holds (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])
    (by simpa [Fin.forall_fin_succ] using ⟨hu, ha, hb⟩)

private lemma forces_applies (ha : a ∈ K.Domain x) (hb : b ∈ K.Domain x) (hu : u ∈ K.Domain x) :
    x ⊩[b :> a :> u :> bv|fv] (Rew.embSubsts ![#2, #1, #0] ▹ kleeneApp.valⁱ) ↔
      K.Applies x u a b :=
  forces_holds (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])
    (by simpa [Fin.forall_fin_succ] using ⟨hu, ha, hb⟩)

variable {φ ψ : Semiformulaᵢ ℒₒᵣ ξ n}

private lemma forces_subst_zero : x ⊩[b :> a :> u :> bv|fv]
    (realizer q φ ⇜ (#0 :> fun i ↦ #(i.succ.succ.succ))) ↔ x ⊩[b :> bv|fv] realizer q φ :=
  Forces.subst (Fin.cases (by simp) (by simp)) (Fin.cases rfl fun _ ↦ rfl)

private lemma forces_subst_zero_one {φ : Semiformulaᵢ ℒₒᵣ ξ (n + 1)} :
    x ⊩[b :> a :> u :> bv|fv] (realizer q φ ⇜ (#0 :> #1 :> fun i ↦ #(i.succ.succ.succ))) ↔
      x ⊩[b :> a :> bv|fv] realizer q φ :=
  Forces.subst (Fin.cases (by simp) <| Fin.cases (by simp) (by simp))
    (Fin.cases rfl <| Fin.cases rfl fun _ ↦ rfl)

section

variable (hu : u ∈ K.Domain x)

include hu

lemma forces_realizer_and : x ⊩[u :> bv|fv] realizer q (φ ⋏ ψ) ↔
    ∃ a b, K.IsPair x u a b ∧ x ⊩[a :> bv|fv] realizer q φ ∧ x ⊩[b :> bv|fv] realizer q ψ := by
  have h₁ {a b} : x ⊩[b :> a :> u :> bv|fv] (realizer q φ ⇜ (#1 :> fun i ↦ #(i.succ.succ.succ))) ↔
      x ⊩[a :> bv|fv] realizer q φ :=
    Forces.subst (Fin.cases (by simp) (by simp)) (Fin.cases rfl fun _ ↦ rfl)
  simp only [realizer, Forces.ex, Forces.and, h₁, forces_subst_zero]
  constructor
  · rintro ⟨a, ha, b, hb, h, h'⟩
    exact ⟨a, b, (forces_isPair ha hb hu).mp h, h'⟩
  · rintro ⟨a, b, h, h'⟩
    exact ⟨a, h.mem_left, b, h.mem_right, (forces_isPair h.mem_left h.mem_right hu).mpr h, h'⟩

lemma forces_realizer_or : x ⊩[u :> bv|fv] realizer q (φ ⋎ ψ) ↔
    ∃ c a, K.IsPair x u c a ∧ (K.IsZero x c ∧ x ⊩[a :> bv|fv] realizer q φ ∨
      K.IsPositive x c ∧ x ⊩[a :> bv|fv] realizer q ψ) := by
  have h₁ {a c} {χ : ArithmeticSemisentence 1} (hc : c ∈ K.Domain x) :
      x ⊩[a :> c :> u :> bv|fv] (Rew.embSubsts ![#1] ▹ χⁱ) ↔ K.Holds x χ ![c] :=
    forces_holds (by simp) (by simp) (by simpa using hc)
  simp only [realizer, Forces.ex, Forces.and, Forces.or, forces_subst_zero]
  constructor
  · rintro ⟨c, hc, a, ha, h, h'⟩
    exact ⟨c, a, (forces_isPair hc ha hu).mp h, h'.imp (And.imp_left (h₁ hc).mp)
      (And.imp_left (h₁ hc).mp)⟩
  · rintro ⟨c, a, h, h'⟩
    have hc := h.mem_left
    exact ⟨c, hc, a, h.mem_right, (forces_isPair hc h.mem_right hu).mpr h,
      h'.imp (And.imp_left (h₁ hc).mpr) (And.imp_left (h₁ hc).mpr)⟩

lemma forces_realizer_imp : x ⊩[u :> bv|fv] realizer q (φ 🡒 ψ) ↔
    (∀ y, x ≼ y → ∀ a ∈ K.Domain y, y ⊩[a :> bv|fv] realizer q φ →
      ∃ w, K.Applies y u a w ∧ y ⊩[w :> bv|fv] realizer q ψ) ∧
    (q = true → x ⊩[bv|fv] (φ 🡒 ψ)) := by
  have h₁ {y : K.World} {a} : y ⊩[a :> u :> bv|fv] (realizer q φ ⇜ (#0 :> fun i ↦ #(i.succ.succ))) ↔
      y ⊩[a :> bv|fv] realizer q φ :=
    Forces.subst (Fin.cases (by simp) (by simp)) (Fin.cases rfl fun _ ↦ rfl)
  have h₂ : x ⊩[u :> bv|fv] (∀¹ (realizer q φ ⇜ (#0 :> fun i ↦ #(i.succ.succ)) 🡒
      ∃¹ (Rew.embSubsts ![#2, #1, #0] ▹ kleeneApp.valⁱ ⋏
        realizer q ψ ⇜ (#0 :> fun i ↦ #(i.succ.succ.succ))))) ↔
      ∀ y, x ≼ y → ∀ a ∈ K.Domain y, y ⊩[a :> bv|fv] realizer q φ →
        ∃ w, K.Applies y u a w ∧ y ⊩[w :> bv|fv] realizer q ψ := by
    simp only [Forces.all, Forces.imply, Forces.ex, Forces.and, h₁, forces_subst_zero]
    constructor
    · intro h y hy a ha h'
      obtain ⟨w, hw, h₃, h₄⟩ := h y hy a ha y (K.rel_refl y) h'
      exact ⟨w, (forces_applies ha hw (K.domain_monotone hy hu)).mp h₃, h₄⟩
    · intro h y hy a ha z hz h'
      obtain ⟨w, h₃, h₄⟩ := h z (K.rel_trans hy hz) a (K.domain_monotone hz ha) h'
      exact ⟨w, h₃.mem_right, (forces_applies h₃.mem_left h₃.mem_right h₃.mem).mpr h₃, h₄⟩
  cases q with
  | false => simpa [realizer] using h₂
  | true =>
    simp only [realizer, ite_true, Forces.and, h₂, Forces.bShift, forall_const]

lemma forces_realizer_all {φ : Semiformulaᵢ ℒₒᵣ ξ (n + 1)} :
    x ⊩[u :> bv|fv] realizer q (∀¹ φ) ↔ ∀ y, x ≼ y → ∀ a ∈ K.Domain y,
      ∃ w, K.Applies y u a w ∧ y ⊩[w :> a :> bv|fv] realizer q φ := by
  simp only [realizer, Forces.all, Forces.ex, Forces.and, forces_subst_zero_one]
  apply forall₂_congr
  intro y hy
  apply forall₂_congr
  intro a ha
  constructor
  · rintro ⟨w, hw, h, h'⟩
    exact ⟨w, (forces_applies ha hw (K.domain_monotone hy hu)).mp h, h'⟩
  · rintro ⟨w, h, h'⟩
    exact ⟨w, h.mem_right, (forces_applies ha h.mem_right h.mem).mpr h, h'⟩

lemma forces_realizer_exs {φ : Semiformulaᵢ ℒₒᵣ ξ (n + 1)} : x ⊩[u :> bv|fv] realizer q (∃¹ φ) ↔
    ∃ a b, K.IsPair x u a b ∧ x ⊩[b :> a :> bv|fv] realizer q φ := by
  simp only [realizer, Forces.ex, Forces.and, forces_subst_zero_one]
  constructor
  · rintro ⟨a, ha, b, hb, h, h'⟩
    exact ⟨a, b, (forces_isPair ha hb hu).mp h, h'⟩
  · rintro ⟨a, b, h, h'⟩
    exact ⟨a, h.mem_left, b, h.mem_right, (forces_isPair h.mem_left h.mem_right hu).mpr h, h'⟩

end

@[simp, grind =]
lemma forces_realizer_rel {k : ℕ} {r : Language.Rel ℒₒᵣ k} {t : Fin k → Semiterm ℒₒᵣ ξ n} :
    x ⊩[u :> bv|fv] realizer q (.rel r t) ↔ x ⊩[bv|fv] (.rel r t) := by
  simp [realizer, val, Semiterm.val_bShift]

/-- In `𝐪`-realizability a realized formula is true. -/
lemma forces_of_forces_realizer (hu : u ∈ K.Domain x) (h : x ⊩[u :> bv|fv] realizer true φ) :
    x ⊩[bv|fv] φ := by
  induction φ using Semiformulaᵢ.rec' generalizing x u with
  | hRel r v => exact forces_realizer_rel.mp h
  | hFalsum => exact h
  | hAnd φ ψ ihφ ihψ =>
    obtain ⟨a, b, h', h₁, h₂⟩ := (forces_realizer_and hu).mp h
    exact ⟨ihφ h'.mem_left h₁, ihψ h'.mem_right h₂⟩
  | hOr φ ψ ihφ ihψ =>
    obtain ⟨c, a, h', h⟩ := (forces_realizer_or hu).mp h
    exact h.imp (fun h ↦ ihφ h'.mem_right h.2) (fun h ↦ ihψ h'.mem_right h.2)
  | hImp φ ψ => exact ((forces_realizer_imp hu).mp h).2 rfl
  | hAll φ ih =>
    intro y hy a ha
    obtain ⟨w, h₁, h₂⟩ := (forces_realizer_all hu).mp h y hy a ha
    exact ih h₁.mem_right h₂
  | hExs φ ih =>
    obtain ⟨a, b, h', h⟩ := (forces_realizer_exs hu).mp h
    exact ⟨a, h'.mem_left, ih h'.mem_right h⟩

section

variable {fv : ℕ → K.Carrier} {p : K.Carrier} {φ ψ : Propositionᵢ ℒₒᵣ} {e e₀ e₁ e₂ : ℕ}

/-- At the world `x` the index `e` computes from `z` a realizer of `φ`. -/
def Realizes (q : Bool) (x : K.World) (e : ℕ) (z : K.Carrier) (fv : ℕ → K.Carrier)
    (φ : Propositionᵢ ℒₒᵣ) : Prop :=
  ∃ u, K.Computes x e z u ∧ x ⊩[![u]|fv] realizer q φ

@[simp]
lemma forces_realizer_free {φ : Semipropositionᵢ ℒₒᵣ 1} :
    x ⊩[![u]|a :>ₙ fv] realizer q (free φ) ↔ x ⊩[![u, a]|fv] realizer q φ := by
  rw [Rewriting.free, realizer_rew, Rew.q_free]
  apply Forces.free.trans
  apply iff_of_eq
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    obtain rfl := Fin.fin_one_eq_zero i
    exact Fin.lastCases_last

@[simp]
lemma forces_realizer_shift :
    x ⊩[![u]|a :>ₙ fv] realizer q (shift φ) ↔ x ⊩[![u]|fv] realizer q φ := by
  rw [Rewriting.shift, realizer_rew, Rew.q_shift]
  exact Forces.shift

lemma forces_realizer_subst {bv : Fin n → K.Carrier} (hu : u ∈ K.Domain x)
    (hbv : ∀ i, bv i ∈ K.Domain x) (hfv : ∀ i, fv i ∈ K.Domain x) {φ : Semipropositionᵢ ℒₒᵣ 1}
    {t : SyntacticSemiterm ℒₒᵣ n} :
    x ⊩[u :> bv|fv] realizer q (φ/[t]) ↔ x ⊩[![u, K.val x bv fv t]|fv] realizer q φ := by
  have h : ∀ i, (u :> bv) i ∈ K.Domain x := Fin.cases hu hbv
  rw [Rewriting.subst, realizer_rew]
  apply (Forces.rew (fun i ↦ stable_of_mem h hfv _) fun i ↦ stable_of_mem h hfv _).trans
  apply iff_of_eq
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => simp [val]
  | succ i =>
    rw [Rew.q_bvar_succ]
    simp [val, Semiterm.val_bShift]

/-! ### Rules -/

section

lemma Realizes.mono (h : Realizes q x e z fv φ) (hfv : ∀ i, fv i ∈ K.Domain x) (hy : x ≼ y) :
    Realizes q y e z fv φ := by
  obtain ⟨u, h, h'⟩ := h
  exact ⟨u, h.mono hy, h'.monotone (by simpa using h.mem_right) hfv hy⟩

lemma Realizes.forces (h : Realizes true x e z fv φ) : x ⊩[![]|fv] φ := by
  obtain ⟨u, h, h'⟩ := h
  exact forces_of_forces_realizer h.mem_right h'

variable (hK : K ⊧* 𝗛𝗔)

include hK

lemma Realizes.fst_comp (h : Realizes q x e z fv φ) (hp : K.IsPair x p z a) :
    Realizes q x (KleeneIndex.comp KleeneIndex.fst e) p fv φ := by
  obtain ⟨u, h, h'⟩ := h
  exact ⟨u, .comp hK (hp.fst hK) h, h'⟩

lemma Realizes.imp (hz : z ∈ K.Domain x) (h : ∀ y, x ≼ y → ∀ a p, K.IsPair y p z a →
      y ⊩[![a]|fv] realizer q φ → Realizes q y e p fv ψ)
    (ht : q = true → x ⊩[![]|fv] (φ 🡒 ψ)) :
    Realizes q x (KleeneIndex.curry e) z fv (φ 🡒 ψ) := by
  obtain ⟨s, hs, h'⟩ := exists_computes_curry (e := e) hK hz
  use s, hs
  apply (forces_realizer_imp hs.mem_right).mpr ⟨_, ht⟩
  intro y hy a ha h''
  obtain ⟨p, hp⟩ := exists_isPair hK (K.domain_monotone hy hz) ha
  obtain ⟨u, hu, h⟩ := h y hy a p hp h''
  exact ⟨u, h' hy hp hu, h⟩

lemma Realizes.all {φ : Semipropositionᵢ ℒₒᵣ 1} (hz : z ∈ K.Domain x)
    (h : ∀ y, x ≼ y → ∀ a p, K.IsPair y p z a → Realizes q y e p (a :>ₙ fv) (free φ)) :
    Realizes q x (KleeneIndex.curry e) z fv (∀¹ φ) := by
  obtain ⟨s, hs, h'⟩ := exists_computes_curry (e := e) hK hz
  use s, hs
  apply (forces_realizer_all hs.mem_right).mpr
  intro y hy a ha
  obtain ⟨p, hp⟩ := exists_isPair hK (K.domain_monotone hy hz) ha
  obtain ⟨u, hu, h⟩ := h y hy a p hp
  exact ⟨u, h' hy hp hu, forces_realizer_free.mp h⟩

lemma Realizes.and (h₁ : Realizes q x e₁ z fv φ) (h₂ : Realizes q x e₂ z fv ψ) :
    Realizes q x (KleeneIndex.pair e₁ e₂) z fv (φ ⋏ ψ) := by
  obtain ⟨a, ha, h₁⟩ := h₁
  obtain ⟨b, hb, h₂⟩ := h₂
  obtain ⟨p, hp⟩ := exists_isPair hK ha.mem_right hb.mem_right
  exact ⟨p, ha.pair hK hb hp, (forces_realizer_and hp.mem).mpr ⟨a, b, hp, h₁, h₂⟩⟩

lemma Realizes.and_left (h : Realizes q x e z fv (φ ⋏ ψ)) :
    Realizes q x (KleeneIndex.comp e KleeneIndex.fst) z fv φ := by
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨a, b, hp', h, -⟩ := (forces_realizer_and hp.mem_right).mp h
  exact ⟨a, hp.comp hK (hp'.fst hK), h⟩

lemma Realizes.and_right (h : Realizes q x e z fv (φ ⋏ ψ)) :
    Realizes q x (KleeneIndex.comp e KleeneIndex.snd) z fv ψ := by
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨a, b, hp', -, h⟩ := (forces_realizer_and hp.mem_right).mp h
  exact ⟨b, hp.comp hK (hp'.snd hK), h⟩

lemma Realizes.or_left (h : Realizes q x e z fv φ) :
    Realizes q x (KleeneIndex.comp e KleeneIndex.inl) z fv (φ ⋎ ψ) := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨u, c, hu, hp, hc⟩ := exists_computes_inl hK ha.mem_right
  exact ⟨u, ha.comp hK hu, (forces_realizer_or hu.mem_right).mpr ⟨c, a, hp, .inl ⟨hc, h⟩⟩⟩

lemma Realizes.or_right (h : Realizes q x e z fv ψ) :
    Realizes q x (KleeneIndex.comp e KleeneIndex.inr) z fv (φ ⋎ ψ) := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨u, c, hu, hp, hc⟩ := exists_computes_inr hK ha.mem_right
  exact ⟨u, ha.comp hK hu, (forces_realizer_or hu.mem_right).mpr ⟨c, a, hp, .inr ⟨hc, h⟩⟩⟩

lemma Realizes.or_cases (h : Realizes q x e z fv (φ ⋎ ψ)) :
    ∃ c, K.Computes x (KleeneIndex.comp e KleeneIndex.fst) z c ∧
      (K.IsZero x c ∧ Realizes q x (KleeneIndex.comp e KleeneIndex.snd) z fv φ ∨
        K.IsPositive x c ∧ Realizes q x (KleeneIndex.comp e KleeneIndex.snd) z fv ψ) := by
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨c, a, hp', h⟩ := (forces_realizer_or hp.mem_right).mp h
  have h₁ := hp.comp hK (hp'.snd hK)
  exact ⟨c, hp.comp hK (hp'.fst hK), h.imp (And.imp_right fun h ↦ ⟨a, h₁, h⟩)
    (And.imp_right fun h ↦ ⟨a, h₁, h⟩)⟩

lemma Realizes.mp (h₁ : Realizes q x e₁ z fv (φ 🡒 ψ)) (h₂ : Realizes q x e₂ z fv φ) :
    Realizes q x (KleeneIndex.comp (KleeneIndex.pair e₁ e₂) KleeneIndex.eval) z fv ψ := by
  obtain ⟨s, hs, h₁⟩ := h₁
  obtain ⟨a, ha, h₂⟩ := h₂
  obtain ⟨u, hu, h⟩ := ((forces_realizer_imp hs.mem_right).mp h₁).1 x (K.rel_refl x) a
    ha.mem_right h₂
  obtain ⟨p, hp⟩ := exists_isPair hK hs.mem_right ha.mem_right
  exact ⟨u, .comp hK (hs.pair hK ha hp) (hu.eval hK hp), h⟩

lemma Realizes.specialize {φ : Semipropositionᵢ ℒₒᵣ 1} (hfv : ∀ i, fv i ∈ K.Domain x)
    (h : Realizes q x e₁ z fv (∀¹ φ)) {t : SyntacticTerm ℒₒᵣ}
    (ht : K.Computes x e₂ z (K.val x ![] fv t)) :
    Realizes q x (KleeneIndex.comp (KleeneIndex.pair e₁ e₂) KleeneIndex.eval) z fv (φ/[t]) := by
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨u, hu, h⟩ := (forces_realizer_all hs.mem_right).mp h x (K.rel_refl x) _ ht.mem_right
  obtain ⟨p, hp⟩ := exists_isPair hK hs.mem_right ht.mem_right
  exact ⟨u, .comp hK (hs.pair hK ht hp) (hu.eval hK hp),
    (forces_realizer_subst hu.mem_right (fun i ↦ i.elim0) hfv).mpr h⟩

lemma Realizes.exs {φ : Semipropositionᵢ ℒₒᵣ 1} (hfv : ∀ i, fv i ∈ K.Domain x)
    {t : SyntacticTerm ℒₒᵣ} (ht : K.Computes x e₁ z (K.val x ![] fv t))
    (h : Realizes q x e₂ z fv (φ/[t])) :
    Realizes q x (KleeneIndex.pair e₁ e₂) z fv (∃¹ φ) := by
  obtain ⟨b, hb, h⟩ := h
  obtain ⟨p, hp⟩ := exists_isPair hK ht.mem_right hb.mem_right
  exact ⟨p, ht.pair hK hb hp, (forces_realizer_exs hp.mem).mpr
    ⟨_, b, hp, (forces_realizer_subst hb.mem_right (fun i ↦ i.elim0) hfv).mp h⟩⟩

end

/-! ### Derivations -/

section

variable {Γ : LJ.Sequent ℒₒᵣ} {v : ℕ → ℕ} {ρ : Propositionᵢ ℒₒᵣ → ℕ}

open Classical in
private lemma realizes_update (h : ∀ ψ ∈ Γ, Realizes q x (ρ ψ) z fv ψ)
    (h' : Realizes q x e z fv φ) :
    ∀ ψ ∈ Γ + ⦃φ⦄, Realizes q x (Function.update ρ φ e ψ) z fv ψ := by
  intro ψ hψ
  by_cases e : ψ = φ
  · subst e
    simpa using h'
  · rw [Function.update_of_ne e]
    exact h ψ ((Multiset.mem_add.mp hψ).resolve_right (by simpa using e))

private lemma computes_cons (h : K.Computes x e z a) (hv : ∀ i, K.Computes x (v i) z (fv i)) :
    ∀ i, K.Computes x ((e :>ₙ v : ℕ → ℕ) i) z ((a :>ₙ fv : ℕ → K.Carrier) i)
  | 0 => h
  | i + 1 => hv i

private lemma realizes_shift {e : ℕ} (h : Realizes q x e z fv φ) :
    Realizes q x e z (a :>ₙ fv) (shift φ) := by
  obtain ⟨u, h, h'⟩ := h
  exact ⟨u, h, forces_realizer_shift.mpr h'⟩

/-- A realizer of `Ξ` is computed from the values of the free variables, given by `v`, and realizers
of the formulas in `Γ`, given by `ρ`. -/
def IsRealizedSequent (q : Bool) (Γ : LJ.Sequent ℒₒᵣ) (Ξ : LJ.Head ℒₒᵣ) : Prop :=
  ∀ (v : ℕ → ℕ) (ρ : Propositionᵢ ℒₒᵣ → ℕ), ∃ e, ∀ {K : Kripke.Structure.{0, 0} ℒₒᵣ}, K ⊧* 𝗛𝗔 →
    ∀ {x : K.World} {z} {fv : ℕ → K.Carrier}, (∀ i, K.Computes x (v i) z (fv i)) →
      (∀ φ ∈ Γ, Realizes q x (ρ φ) z fv φ) → Ξ.elim False (Realizes q x e z fv)

namespace IsRealizedSequent

variable {Δ : LJ.Sequent ℒₒᵣ} {Ξ : LJ.Head ℒₒᵣ}

open Classical in
private lemma cut (h₁ : IsRealizedSequent q Γ (some φ)) (h₂ : IsRealizedSequent q (Δ + ⦃φ⦄) Ξ) :
    IsRealizedSequent q (Γ + Δ) Ξ := by
  intro v ρ
  obtain ⟨e₁, h₁⟩ := h₁ v ρ
  obtain ⟨e₂, h₂⟩ := h₂ v (Function.update ρ φ e₁)
  use e₂
  intro K hK x z fv hv hΓ
  obtain ⟨hΓ, hΔ⟩ := Multiset.forall_mem_add.mp hΓ
  exact h₂ hK hv (realizes_update hΔ (h₁ hK hv hΓ))

open Classical in
private lemma positiveImply (d : Γ + ⦃φ⦄ ⊢ᴸᴶ¹ some ψ) (h : IsRealizedSequent q (Γ + ⦃φ⦄) (some ψ)) :
    IsRealizedSequent q Γ (some (φ 🡒 ψ)) := by
  intro v ρ
  obtain ⟨e, h⟩ := h (fun i ↦ KleeneIndex.comp KleeneIndex.fst (v i))
    (Function.update (fun ψ ↦ KleeneIndex.comp KleeneIndex.fst (ρ ψ)) φ KleeneIndex.snd)
  use KleeneIndex.curry e
  intro K hK x z fv hv hΓ
  have hfv i := (hv i).mem_right
  apply Realizes.imp hK ((hv 0).mem_left)
  · intro y hy a p hp ha
    apply h hK (fun i ↦ .comp hK (hp.fst hK) ((hv i).mono hy))
    exact realizes_update (fun ψ hψ ↦ ((hΓ ψ hψ).mono hfv hy).fst_comp hK hp) ⟨a, hp.snd hK, ha⟩
  · rintro rfl
    exact K.sound d.positiveImply x fv hfv fun ψ hψ ↦ (hΓ ψ hψ).forces

open Classical in
private lemma negativeImply (h₁ : IsRealizedSequent q Γ (some φ))
    (h₂ : IsRealizedSequent q (Δ + ⦃ψ⦄) Ξ) : IsRealizedSequent q (Γ + Δ + ⦃φ 🡒 ψ⦄) Ξ := by
  intro v ρ
  obtain ⟨e₁, h₁⟩ := h₁ v ρ
  obtain ⟨e₂, h₂⟩ := h₂ v
    (Function.update ρ ψ (KleeneIndex.comp (KleeneIndex.pair (ρ (φ 🡒 ψ)) e₁) KleeneIndex.eval))
  use e₂
  intro K hK x z fv hv hΓ
  obtain ⟨⟨hΓ, hΔ⟩, hi⟩ := (by simpa only [Multiset.forall_mem_add,
    Multiset.forall_mem_atom] using hΓ)
  exact h₂ hK hv (realizes_update hΔ (hi.mp hK (h₁ hK hv hΓ)))

open Classical in
private lemma negativeAnd (h : IsRealizedSequent q (Γ + {φ, ψ}) Ξ) :
    IsRealizedSequent q (Γ + ⦃φ ⋏ ψ⦄) Ξ := by
  intro v ρ
  obtain ⟨e, h⟩ := h v (Function.update
    (Function.update ρ φ (KleeneIndex.comp (ρ (φ ⋏ ψ)) KleeneIndex.fst)) ψ
      (KleeneIndex.comp (ρ (φ ⋏ ψ)) KleeneIndex.snd))
  use e
  intro K hK x z fv hv hΓ
  obtain ⟨hΓ, hφ⟩ := (by simpa only [Multiset.forall_mem_add,
    Multiset.forall_mem_atom] using hΓ)
  have h₁ := realizes_update (realizes_update hΓ (hφ.and_left hK)) (hφ.and_right hK)
  exact h hK hv fun χ hχ ↦ h₁ χ (by simpa [or_assoc, or_left_comm] using hχ)

private lemma elim_of_computes (h : Ξ.elim False (Realizes q x e₁ z fv))
    (h' : ∀ u, K.Computes x e₁ z u → K.Computes x e₂ z u) :
    Ξ.elim False (Realizes q x e₂ z fv) := by
  cases Ξ with
  -- `exact h` makes the kernel compare `e₁` with `e₂`
  | none => exact False.elim h
  | some φ => exact Exists.imp (fun u ↦ And.imp_left (h' u)) h

open Classical in
private lemma negativeOr (h₁ : IsRealizedSequent q (Γ + ⦃φ⦄) Ξ)
    (h₂ : IsRealizedSequent q (Γ + ⦃ψ⦄) Ξ) : IsRealizedSequent q (Γ + ⦃φ ⋎ ψ⦄) Ξ := by
  intro v ρ
  obtain ⟨e₁, h₁⟩ := h₁ v
    (Function.update ρ φ (KleeneIndex.comp (ρ (φ ⋎ ψ)) KleeneIndex.snd))
  obtain ⟨e₂, h₂⟩ := h₂ v
    (Function.update ρ ψ (KleeneIndex.comp (ρ (φ ⋎ ψ)) KleeneIndex.snd))
  use KleeneIndex.cases (KleeneIndex.comp (ρ (φ ⋎ ψ)) KleeneIndex.fst) e₁ e₂
  intro K hK x z fv hv hΓ
  obtain ⟨hΓ, h⟩ := (by simpa only [Multiset.forall_mem_add,
    Multiset.forall_mem_atom] using hΓ)
  obtain ⟨c, hc, ⟨hc', h⟩ | ⟨hc', h⟩⟩ := h.or_cases hK
  · exact elim_of_computes (h₁ hK hv (realizes_update hΓ h)) fun u hu ↦
      hc.cases hK (.inl ⟨hc', hu⟩)
  · exact elim_of_computes (h₂ hK hv (realizes_update hΓ h)) fun u hu ↦
      hc.cases hK (.inr ⟨hc', hu⟩)

open Classical in
private lemma positiveForall {φ : Semipropositionᵢ ℒₒᵣ 1}
    (h : IsRealizedSequent q Γ⁺ (some (free φ))) : IsRealizedSequent q Γ (some (∀¹ φ)) := by
  intro v ρ
  obtain ⟨e, h⟩ := h
    (KleeneIndex.snd :>ₙ fun i ↦ KleeneIndex.comp KleeneIndex.fst (v i))
    (fun ψ ↦ KleeneIndex.comp KleeneIndex.fst (ρ (Function.invFun shift ψ)))
  use KleeneIndex.curry e
  intro K hK x z fv hv hΓ
  apply Realizes.all hK ((hv 0).mem_left)
  intro y hy a p hp
  apply h hK (computes_cons (hp.snd hK) fun i ↦ .comp hK (hp.fst hK) ((hv i).mono hy))
  intro χ hχ
  obtain ⟨ψ, hψ, rfl⟩ := Multiset.mem_map.mp hχ
  rw [Function.leftInverse_invFun shift_injective ψ]
  exact realizes_shift (((hΓ ψ hψ).mono (fun i ↦ (hv i).mem_right) hy).fst_comp hK hp)

open Classical in
private lemma negativeForall {φ : Semipropositionᵢ ℒₒᵣ 1} {t : SyntacticTerm ℒₒᵣ}
    (h : IsRealizedSequent q (Γ + ⦃φ/[t]⦄) Ξ) : IsRealizedSequent q (Γ + ⦃∀¹ φ⦄) Ξ := by
  intro v ρ
  obtain ⟨e, h⟩ := h v (Function.update ρ (φ/[t])
    (KleeneIndex.comp (KleeneIndex.pair (ρ (∀¹ φ)) (KleeneIndex.term ![] v t)) KleeneIndex.eval))
  use e
  intro K hK x z fv hv hΓ
  obtain ⟨hΓ, hφ⟩ := (by simpa only [Multiset.forall_mem_add,
    Multiset.forall_mem_atom] using hΓ)
  exact h hK hv <| realizes_update hΓ <| hφ.specialize hK (fun i ↦ (hv i).mem_right) <|
    computes_term hK (hv 0).mem_left (fun i ↦ i.elim0) hv t

private lemma elim_of_shift (h : (LJ.Head.shift Ξ).elim False (Realizes q x e z (a :>ₙ fv))) :
    Ξ.elim False (Realizes q x e z fv) := by
  cases Ξ with
  | none => exact False.elim h
  | some φ => exact Exists.imp (fun u ↦ And.imp_right forces_realizer_shift.mp) h

open Classical in
private lemma negativeExists {φ : Semipropositionᵢ ℒₒᵣ 1}
    (h : IsRealizedSequent q (Γ⁺ + ⦃free φ⦄) (LJ.Head.shift Ξ)) :
    IsRealizedSequent q (Γ + ⦃∃¹ φ⦄) Ξ := by
  intro v ρ
  obtain ⟨e, h⟩ := h
    (KleeneIndex.comp (ρ (∃¹ φ)) KleeneIndex.fst :>ₙ v)
    (Function.update (fun ψ ↦ ρ (Function.invFun shift ψ)) (free φ)
      (KleeneIndex.comp (ρ (∃¹ φ)) KleeneIndex.snd))
  use e
  intro K hK x z fv hv hΓ
  obtain ⟨hΓ, p, hp, h'⟩ := (by simpa only [Multiset.forall_mem_add,
    Multiset.forall_mem_atom] using hΓ)
  obtain ⟨a, b, hp', h'⟩ := (forces_realizer_exs hp.mem_right).mp h'
  have h₁ := computes_cons (hp.comp hK (hp'.fst hK)) hv
  have h₂ : ∀ χ ∈ Γ⁺, Realizes q x (ρ (Function.invFun shift χ)) z (a :>ₙ fv) χ := by
    intro χ hχ
    obtain ⟨ψ, hψ, rfl⟩ := Multiset.mem_map.mp hχ
    rw [Function.leftInverse_invFun shift_injective ψ]
    exact realizes_shift (hΓ ψ hψ)
  exact elim_of_shift <| h hK h₁ <| realizes_update h₂
    ⟨b, hp.comp hK (hp'.snd hK), forces_realizer_free.mpr h'⟩

end IsRealizedSequent

/-- Soundness of realizability for derivations of sequents. -/
theorem isRealizedSequent_of_derivation (q : Bool) {Γ : LJ.Sequent ℒₒᵣ} {Ξ : LJ.Head ℒₒᵣ} :
    Γ ⊢ᴸᴶ¹ Ξ → IsRealizedSequent q Γ Ξ
  | .identity R w => fun v ρ ↦ ⟨_, fun _ _ _ _ _ h ↦ h _ (by simp)⟩
  | .cut d₁ d₂ =>
    .cut (isRealizedSequent_of_derivation q d₁) (isRealizedSequent_of_derivation q d₂)
  | .contraction d => fun v ρ ↦ by
    obtain ⟨e, h⟩ := isRealizedSequent_of_derivation q d v ρ
    exact ⟨e, fun hK _ _ _ hv hΓ ↦ h hK hv
      (by simpa only [Multiset.forall_mem_add, Multiset.forall_mem_atom, and_self] using hΓ)⟩
  | .weakening d => fun v ρ ↦ by
    obtain ⟨e, h⟩ := isRealizedSequent_of_derivation q d v ρ
    exact ⟨e, fun hK _ _ _ hv hΓ ↦ h hK hv fun φ hφ ↦ hΓ φ (Multiset.mem_add.mpr (.inl hφ))⟩
  | .weakeningRight d => fun v ρ ↦ by
    obtain ⟨e, h⟩ := isRealizedSequent_of_derivation q d v ρ
    exact ⟨e, fun hK _ _ _ hv hΓ ↦ (h hK hv hΓ).elim⟩
  | .verum => fun v ρ ↦ ⟨KleeneIndex.curry (KleeneIndex.snd), fun hK _ _ _ hv _ ↦
      .imp hK ((hv 0).mem_left) (fun _ _ _ _ _ h ↦ h.elim) fun _ ↦ Forces.verum⟩
  | .falsum => fun v ρ ↦ ⟨0, fun _ _ _ _ _ hΓ ↦ by
      obtain ⟨_, _, h⟩ := hΓ (⊥ : Propositionᵢ ℒₒᵣ) (by simp)
      exact h.elim⟩
  | .positiveImply d => .positiveImply d (isRealizedSequent_of_derivation q d)
  | .negativeImply d₁ d₂ =>
    .negativeImply (isRealizedSequent_of_derivation q d₁) (isRealizedSequent_of_derivation q d₂)
  | .positiveAnd d₁ d₂ => fun v ρ ↦ by
    obtain ⟨e₁, h₁⟩ := isRealizedSequent_of_derivation q d₁ v ρ
    obtain ⟨e₂, h₂⟩ := isRealizedSequent_of_derivation q d₂ v ρ
    exact ⟨_, fun hK _ _ _ hv hΓ ↦ (h₁ hK hv hΓ).and hK (h₂ hK hv hΓ)⟩
  | .negativeAnd d => .negativeAnd (isRealizedSequent_of_derivation q d)
  | .positiveOrLeft d => fun v ρ ↦ by
    obtain ⟨e, h⟩ := isRealizedSequent_of_derivation q d v ρ
    exact ⟨_, fun hK _ _ _ hv hΓ ↦ (h hK hv hΓ).or_left hK⟩
  | .positiveOrRight d => fun v ρ ↦ by
    obtain ⟨e, h⟩ := isRealizedSequent_of_derivation q d v ρ
    exact ⟨_, fun hK _ _ _ hv hΓ ↦ (h hK hv hΓ).or_right hK⟩
  | .negativeOr d₁ d₂ =>
    .negativeOr (isRealizedSequent_of_derivation q d₁) (isRealizedSequent_of_derivation q d₂)
  | .positiveForall d => .positiveForall (isRealizedSequent_of_derivation q d)
  | .negativeForall d => .negativeForall (isRealizedSequent_of_derivation q d)
  | .positiveExists (t := t) d => fun v ρ ↦ by
    obtain ⟨e, h⟩ := isRealizedSequent_of_derivation q d v ρ
    exact ⟨KleeneIndex.pair (KleeneIndex.term ![] v t) e, fun hK _ _ _ hv hΓ ↦
      .exs hK (fun i ↦ (hv i).mem_right)
        (computes_term hK (hv 0).mem_left (fun i ↦ i.elim0) hv t) (h hK hv hΓ)⟩
  | .negativeExists d => .negativeExists (isRealizedSequent_of_derivation q d)

end

end

/-! ## Realizers of the axioms of `𝗛𝗔` -/

/-- A realized instance of `φ` is true. -/
def IsReflecting (q : Bool) (φ : Semisentenceᵢ ℒₒᵣ n) : Prop :=
  ∀ {K : Kripke.Structure.{0, 0} ℒₒᵣ} {x : K.World} {u} {bv : Fin n → K.Carrier},
    u ∈ K.Domain x → x ⊩[u :> bv|Empty.elim] realizer q φ → x ⊩[bv|Empty.elim] φ

namespace IsReflecting

lemma rel {k : ℕ} (r : Language.Rel ℒₒᵣ k) (t : Fin k → ClosedSemiterm ℒₒᵣ n) :
    IsReflecting q (.rel r t) := fun _ h ↦ forces_realizer_rel.mp h

lemma and {φ ψ : Semisentenceᵢ ℒₒᵣ n} (hφ : IsReflecting q φ) (hψ : IsReflecting q ψ) :
    IsReflecting q (φ ⋏ ψ) := by
  intro K x u bv hu h
  obtain ⟨a, b, hp, h₁, h₂⟩ := (forces_realizer_and hu).mp h
  exact ⟨hφ hp.mem_left h₁, hψ hp.mem_right h₂⟩

lemma conj : ∀ {k : ℕ} {φ : Fin k → Semisentenceᵢ ℒₒᵣ n}, (∀ i, IsReflecting q (φ i)) →
    IsReflecting q (Matrix.conj φ)
  | 0, _, _ => fun _ _ ↦ Forces.verum
  | _ + 1, _, h => and (h 0) (conj fun i ↦ h i.succ)

end IsReflecting

/-- Realizers of the true instances of `φ` are computed from the values of its variables. -/
def IsSelfRealizing (q : Bool) (φ : Semisentenceᵢ ℒₒᵣ n) : Prop :=
  ∀ v : Fin n → ℕ, ∃ e, ∀ {K : Kripke.Structure.{0, 0} ℒₒᵣ}, K ⊧* 𝗛𝗔 →
    ∀ {x : K.World} {z} {bv : Fin n → K.Carrier}, z ∈ K.Domain x →
      (∀ i, K.Computes x (v i) z (bv i)) → x ⊩[bv|Empty.elim] φ →
        ∃ u, K.Computes x e z u ∧ x ⊩[u :> bv|Empty.elim] realizer q φ

namespace IsSelfRealizing

variable {φ ψ : Semisentenceᵢ ℒₒᵣ n}

lemma rel {k : ℕ} (r : Language.Rel ℒₒᵣ k) (t : Fin k → ClosedSemiterm ℒₒᵣ n) :
    IsSelfRealizing q (.rel r t) := by
  intro v
  use KleeneIndex.inl
  intro K hK x z bv hz hv h
  obtain ⟨u, _, hu, -⟩ := exists_computes_inl hK hz
  exact ⟨u, hu, forces_realizer_rel.mpr h⟩

lemma falsum : IsSelfRealizing q (⊥ : Semisentenceᵢ ℒₒᵣ n) :=
  fun _ ↦ ⟨0, fun _ _ _ _ _ _ h ↦ h.elim⟩

lemma imply (hφ : IsReflecting q φ) (hψ : ∀ v : Fin n → ℕ, ∃ e,
      ∀ {K : Kripke.Structure.{0, 0} ℒₒᵣ}, K ⊧* 𝗛𝗔 → ∀ {x : K.World} {z} {bv : Fin n → K.Carrier},
        z ∈ K.Domain x → (∀ i, K.Computes x (v i) z (bv i)) → x ⊩[bv|Empty.elim] φ →
          x ⊩[bv|Empty.elim] ψ → ∃ u, K.Computes x e z u ∧ x ⊩[u :> bv|Empty.elim] realizer q ψ) :
    IsSelfRealizing q (φ 🡒 ψ) := by
  intro v
  obtain ⟨e, h⟩ := hψ fun i ↦ KleeneIndex.comp KleeneIndex.fst (v i)
  use KleeneIndex.curry e
  intro K hK x z bv hz hv hi
  obtain ⟨s, hs, h'⟩ := exists_computes_curry (e := e) hK hz
  use s, hs
  apply (forces_realizer_imp hs.mem_right).mpr ⟨_, fun _ ↦ hi⟩
  intro y hy a ha h''
  obtain ⟨p, hp⟩ := exists_isPair hK (K.domain_monotone hy hz) ha
  have h'' := hφ ha h''
  obtain ⟨u, hu, h⟩ := h hK hp.mem (fun i ↦ .comp hK (hp.fst hK) ((hv i).mono hy)) h''
    (hi y hy h'')
  exact ⟨u, h' hy hp hu, h⟩

lemma imply_of_isReflecting (hφ : IsReflecting q φ) (hψ : IsSelfRealizing q ψ) :
    IsSelfRealizing q (φ 🡒 ψ) :=
  imply hφ fun v ↦ (hψ v).imp fun _ h _ hK _ _ _ hz hv _ ↦ h hK hz hv

lemma rel_imply {k : ℕ} {r : Language.Rel ℒₒᵣ k} {t : Fin k → ClosedSemiterm ℒₒᵣ n}
    (hψ : IsSelfRealizing q ψ) : IsSelfRealizing q (.rel r t 🡒 ψ) :=
  imply_of_isReflecting (IsReflecting.rel r t) hψ

lemma all {φ : Semisentenceᵢ ℒₒᵣ (n + 1)} (hφ : IsSelfRealizing q φ) :
    IsSelfRealizing q (∀¹ φ) := by
  intro v
  obtain ⟨e, h⟩ := hφ (KleeneIndex.snd :> fun i ↦ KleeneIndex.comp KleeneIndex.fst (v i))
  use KleeneIndex.curry e
  intro K hK x z bv hz hv hi
  obtain ⟨s, hs, h'⟩ := exists_computes_curry (e := e) hK hz
  use s, hs
  apply (forces_realizer_all hs.mem_right).mpr
  intro y hy a ha
  obtain ⟨p, hp⟩ := exists_isPair hK (K.domain_monotone hy hz) ha
  obtain ⟨u, hu, h⟩ := h hK hp.mem
    (Fin.cases (hp.snd hK) fun i ↦ .comp hK (hp.fst hK) ((hv i).mono hy)) (hi y hy a ha)
  exact ⟨u, h' hy hp hu, h⟩

lemma allClosure : ∀ {n : ℕ} {φ : Semisentenceᵢ ℒₒᵣ n}, IsSelfRealizing q φ →
    IsSelfRealizing q (∀¹* φ)
  | 0, _, h => h
  | _ + 1, φ, h => allClosure (φ := ∀¹ φ) h.all

private lemma or {φ ψ : Semisentenceᵢ ℒₒᵣ n} (χ₁ χ₂ : 𝚺ᴬ₁.Semisentence 2)
    (s t : ClosedSemiterm ℒₒᵣ n)
    (h₁ : ∀ {K : Kripke.Structure.{0, 0} ℒₒᵣ} {x : K.World} {bv : Fin n → K.Carrier},
      (∀ i, ![K.val x bv Empty.elim s, K.val x bv Empty.elim t] i ∈ K.Domain x) →
        (K.Holds x χ₁.val ![K.val x bv Empty.elim s, K.val x bv Empty.elim t] ↔
          x ⊩[bv|Empty.elim] φ))
    (h₂ : ∀ {K : Kripke.Structure.{0, 0} ℒₒᵣ} {x : K.World} {bv : Fin n → K.Carrier},
      (∀ i, ![K.val x bv Empty.elim s, K.val x bv Empty.elim t] i ∈ K.Domain x) →
        (K.Holds x χ₂.val ![K.val x bv Empty.elim s, K.val x bv Empty.elim t] ↔
          x ⊩[bv|Empty.elim] ψ))
    (hφ : IsSelfRealizing q φ) (hψ : IsSelfRealizing q ψ) : IsSelfRealizing q (φ ⋎ ψ) := by
  intro v
  obtain ⟨e₁, hφ⟩ := hφ v
  obtain ⟨e₂, hψ⟩ := hψ v
  obtain ⟨e, he⟩ := exists_decision χ₁ χ₂ (KleeneIndex.term v (fun _ ↦ 0) s)
    (KleeneIndex.term v (fun _ ↦ 0) t)
  use KleeneIndex.cases e (KleeneIndex.comp e₁ KleeneIndex.inl)
    (KleeneIndex.comp e₂ KleeneIndex.inr)
  intro K hK x z bv hz hv h
  have hs := computes_term hK (fv := Empty.elim) (j := fun _ ↦ 0) hz hv (fun i ↦ i.elim) s
  have ht := computes_term hK (fv := Empty.elim) (j := fun _ ↦ 0) hz hv (fun i ↦ i.elim) t
  have hm : ∀ i, ![K.val x bv Empty.elim s, K.val x bv Empty.elim t] i ∈ K.Domain x :=
    Fin.forall_fin_two.mpr ⟨hs.mem_right, ht.mem_right⟩
  obtain ⟨c, hc, ⟨hc', h⟩ | ⟨hc', h⟩⟩ := he hK hs ht <| h.imp (h₁ hm).mpr (h₂ hm).mpr
  · obtain ⟨a, ha, h⟩ := hφ hK hz hv ((h₁ hm).mp h)
    obtain ⟨u, d, hu, hp, hd⟩ := exists_computes_inl hK ha.mem_right
    exact ⟨u, hc.cases hK (.inl ⟨hc', ha.comp hK hu⟩),
      (forces_realizer_or hu.mem_right).mpr ⟨d, a, hp, .inl ⟨hd, h⟩⟩⟩
  · obtain ⟨a, ha, h⟩ := hψ hK hz hv ((h₂ hm).mp h)
    obtain ⟨u, d, hu, hp, hd⟩ := exists_computes_inr hK ha.mem_right
    exact ⟨u, hc.cases hK (.inr ⟨hc', ha.comp hK hu⟩),
      (forces_realizer_or hu.mem_right).mpr ⟨d, a, hp, .inr ⟨hd, h⟩⟩⟩

private lemma holds_eq_iff {bv : Fin n → K.Carrier} {s t : ClosedSemiterm ℒₒᵣ n}
    (hm : ∀ i, ![K.val x bv Empty.elim s, K.val x bv Empty.elim t] i ∈ K.Domain x) :
    K.Holds x “a b. a = b” ![K.val x bv Empty.elim s, K.val x bv Empty.elim t] ↔
      x ⊩[bv|Empty.elim] (ᵢ“!!s = !!t”) := by
  have e : (“a b. a = b” : ArithmeticSemisentence 2)ⁱ = ᵢ“a b. a = b” := by
    simp [Semiformula.Operator.eq_def]
  rw [Holds, and_iff_right hm, e]
  exact iff_of_eq <| congrArg ((K.str x).rel _) <| funext <| Fin.forall_fin_two.mpr ⟨rfl, rfl⟩

private lemma holds_lt_iff {bv : Fin n → K.Carrier} {s t : ClosedSemiterm ℒₒᵣ n}
    (hm : ∀ i, ![K.val x bv Empty.elim s, K.val x bv Empty.elim t] i ∈ K.Domain x) :
    K.Holds x “a b. a < b” ![K.val x bv Empty.elim s, K.val x bv Empty.elim t] ↔
      x ⊩[bv|Empty.elim] (ᵢ“!!s < !!t”) := by
  have e : (“a b. a < b” : ArithmeticSemisentence 2)ⁱ = ᵢ“a b. a < b” := by
    simp [Semiformula.Operator.lt_def]
  rw [Holds, and_iff_right hm, e]
  exact iff_of_eq <| congrArg ((K.str x).rel _) <| funext <| Fin.forall_fin_two.mpr ⟨rfl, rfl⟩

lemma le (s t : ClosedSemiterm ℒₒᵣ n) : IsSelfRealizing q (ᵢ“!!s ≤ !!t”) :=
  or (.mkSigma “a b. a = b”) (.mkSigma “a b. a < b”) s t holds_eq_iff holds_lt_iff
    (rel _ _) (rel _ _)

lemma trichotomy (s t : ClosedSemiterm ℒₒᵣ n) :
    IsSelfRealizing q (ᵢ“!!s < !!t ∨ !!s = !!t ∨ !!t < !!s”) := by
  have h {K : Kripke.Structure ℒₒᵣ} {x : K.World} {bv : Fin n → K.Carrier}
      (hm : ∀ i, ![K.val x bv Empty.elim s, K.val x bv Empty.elim t] i ∈ K.Domain x) :
      K.Holds x “a b. b < a” ![K.val x bv Empty.elim s, K.val x bv Empty.elim t] ↔
        x ⊩[bv|Empty.elim] (ᵢ“!!t < !!s”) := by
    have e : (“a b. b < a” : ArithmeticSemisentence 2)ⁱ = ᵢ“a b. b < a” := by
      simp [Semiformula.Operator.lt_def]
    rw [Holds, and_iff_right hm, e]
    exact iff_of_eq <| congrArg ((K.str x).rel _) <| funext <| Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  apply or (.mkSigma “a b. a < b”) (.mkSigma “a b. a = b ∨ b < a”) s t holds_lt_iff _
    (rel _ _) <| or (.mkSigma “a b. a = b”) (.mkSigma “a b. b < a”) s t holds_eq_iff h
      (rel _ _) (rel _ _)
  intro K x bv hm
  rw [Forces.or, ← holds_eq_iff hm, ← h hm, Holds, Holds, Holds, ← and_or_left]
  exact Iff.rfl

lemma exs_add_eq :
    IsSelfRealizing q (ᵢ“y x. x < y → ∃ z, z < y + 1 ∧ x + z = y” : Semisentenceᵢ ℒₒᵣ 2) := by
  apply imply (IsReflecting.rel _ _)
  intro v
  obtain ⟨e, he⟩ := exists_sub (v 1) (v 0)
  use e
  intro K hK x z bv hz hv h _
  have hm : ∀ i, ![bv 1, bv 0] i ∈ K.Domain x :=
    Fin.forall_fin_two.mpr ⟨(hv 1).mem_right, (hv 0).mem_right⟩
  obtain ⟨u, c, v, d, w, hu, hp, hp', h₁, h₂⟩ :=
    he hK (hv 1) (hv 0) ((holds_lt_iff (s := #1) (t := #0) hm).mpr h)
  have e₁ : (“a b c. c < b + 1” : ArithmeticSemisentence 3)ⁱ = ᵢ“a b c. c < b + 1” := by
    simp [Semiformula.Operator.lt_def]
  have e₂ : (“a b c. a + c = b” : ArithmeticSemisentence 3)ⁱ = ᵢ“a b c. a + c = b” := by
    simp [Semiformula.Operator.eq_def]
  rw [Holds, e₁] at h₁
  rw [Holds, e₂] at h₂
  have h₃ : (fun i ↦ K.val x ![bv 1, bv 0, c] Empty.elim (![#2, ‘#1 + 1’] i)) =
      fun i ↦ K.val x (c :> bv) Empty.elim (![#0, ‘#1 + 1’] i) :=
    funext <| Fin.forall_fin_two.mpr ⟨rfl, congrArg ((K.str x).func _) <| funext <|
      Fin.forall_fin_two.mpr ⟨rfl, congrArg ((K.str x).func _) (funext fun i ↦ i.elim0)⟩⟩
  have h₄ : (fun i ↦ K.val x ![bv 1, bv 0, c] Empty.elim (![‘#0 + #2’, #1] i)) =
      fun i ↦ K.val x (c :> bv) Empty.elim (![‘#2 + #0’, #1] i) :=
    funext <| Fin.forall_fin_two.mpr ⟨congrArg ((K.str x).func _) <| funext <|
      Fin.forall_fin_two.mpr ⟨rfl, rfl⟩, rfl⟩
  use u, hu
  apply (forces_realizer_exs hu.mem_right).mpr
  use c, v, hp
  apply (forces_realizer_and hp.mem_right).mpr
  use d, w, hp'
  constructor
  · exact forces_realizer_rel.mpr <| Forces.rel.mpr <| h₃ ▸ Forces.rel.mp h₁.2
  · exact forces_realizer_rel.mpr <| Forces.rel.mpr <| h₄ ▸ Forces.rel.mp h₂.2

lemma of_mem_iPeanoMinus {σ : Sentenceᵢ ℒₒᵣ} (hσ : σ ∈ 𝗶𝗣𝗔⁻) : IsSelfRealizing q σ := by
  cases hσ with
  | equal σ hσ =>
    cases hσ with
    | refl => exact .all (.rel _ _)
    | symm => exact .all (.all (.rel_imply (.rel _ _)))
    | trans => exact .all (.all (.all (.rel_imply (.rel_imply (.rel _ _)))))
    | funcExt f =>
      exact .allClosure <|
        .imply_of_isReflecting (IsReflecting.conj fun _ ↦ IsReflecting.rel _ _) (.rel _ _)
    | relExt r =>
      exact .allClosure <| .imply_of_isReflecting
        (IsReflecting.conj fun _ ↦ IsReflecting.rel _ _) (.rel_imply (.rel _ _))
  | addEqOfLt => exact .all (.all .exs_add_eq)
  | zeroLe => exact .all (.le _ _)
  | oneLeOfZeroLt => exact .all (.rel_imply (.le _ _))
  | ltTri => exact .all (.all (.trichotomy _ _))
  | zeroLtOne => exact .rel _ _
  | addZero | mulZero | mulOne => exact .all (.rel _ _)
  | addComm | mulComm => exact .all (.all (.rel _ _))
  | addAssoc | mulAssoc | distr => exact .all (.all (.all (.rel _ _)))
  | ltIrrefl => exact .all (.rel_imply .falsum)
  | addLtAdd => exact .all (.all (.all (.rel_imply (.rel _ _))))
  | mulLtMul | ltTrans =>
    exact .all <| .all <| .all <| .imply_of_isReflecting
      (IsReflecting.and (IsReflecting.rel _ _) (IsReflecting.rel _ _)) (.rel _ _)

end IsSelfRealizing

/-! ### Induction -/

/-- Primitive recursion from the realizer `&0` of the premises of an induction axiom gives a
realizer of `φ` at `#0`. -/
private noncomputable def recursionFormula (q : Bool) (φ : Semipropositionᵢ ℒₒᵣ 1) :
    Semipropositionᵢ ℒₒᵣ 1 :=
  ∃¹ ∃¹ (Rew.embSubsts ![#1, &0, #2] ▹ pairDef.valⁱ ⋏
    Rew.embSubsts ![#1, #0] ▹ (kleeneAppAt KleeneIndex.primrec).valⁱ ⋏
      shift (realizer q φ) ⇜ ![#0, #2])

private lemma forces_recursionFormula {fv : ℕ → K.Carrier} {φ : Semipropositionᵢ ℒₒᵣ 1}
    (ha : a ∈ K.Domain x) (hc : c ∈ K.Domain x) :
    x ⊩[![c]|a :>ₙ fv] recursionFormula q φ ↔ ∃ b u, K.IsPair x b a c ∧
      K.Computes x KleeneIndex.primrec b u ∧ x ⊩[![u, c]|fv] realizer q φ := by
  have h₁ {b u} (hb : b ∈ K.Domain x) (hu : u ∈ K.Domain x) :
      x ⊩[u :> b :> ![c]|a :>ₙ fv] (Rew.embSubsts ![#1, &0, #2] ▹ pairDef.valⁱ) ↔
        K.IsPair x b a c :=
    forces_holds (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])
      (by simpa [Fin.forall_fin_succ] using ⟨hb, ha, hc⟩)
  have h₂ {b u} (hb : b ∈ K.Domain x) (hu : u ∈ K.Domain x) :
      x ⊩[u :> b :> ![c]|a :>ₙ fv]
        (Rew.embSubsts ![#1, #0] ▹ (kleeneAppAt KleeneIndex.primrec).valⁱ) ↔
          K.Computes x KleeneIndex.primrec b u :=
    forces_holds (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])
      (by simpa [Fin.forall_fin_succ] using ⟨hb, hu⟩)
  have h₃ {b u} : x ⊩[u :> b :> ![c]|a :>ₙ fv] (shift (realizer q φ) ⇜ ![#0, #2]) ↔
      x ⊩[![u, c]|fv] realizer q φ :=
    (Forces.subst (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])).trans
      Forces.shift
  simp only [recursionFormula, Forces.ex, Forces.and, h₃]
  constructor
  · rintro ⟨b, hb, u, hu, h, h', h''⟩
    exact ⟨b, u, (h₁ hb hu).mp h, (h₂ hb hu).mp h', h''⟩
  · rintro ⟨b, u, h, h', h''⟩
    have hb := h.mem
    have hu := h'.mem_right
    exact ⟨b, hb, u, hu, (h₁ hb hu).mpr h, (h₂ hb hu).mpr h', h''⟩

lemma isRealizedSequent_succIndᵢ (φ : Semipropositionᵢ ℒₒᵣ 1) :
    IsRealizedSequent q 0 (some (succIndᵢ φ)) := by
  intro v _
  use KleeneIndex.curry <| KleeneIndex.curry <| KleeneIndex.comp (KleeneIndex.pair
    (KleeneIndex.comp KleeneIndex.fst KleeneIndex.snd) KleeneIndex.snd) KleeneIndex.primrec
  intro K hK x z fv hv _
  have hfv i := (hv i).mem_right
  have h := Forces.of_univCl (hK.models_set (.inr ⟨φ, trivial, rfl⟩)) x hfv
  change Realizes q x _ z fv (succIndᵢ φ)
  rw [succIndᵢ_eq] at h ⊢
  apply Realizes.imp hK (hv 0).mem_left _ fun _ ↦ h
  clear h
  intro y hy p p₁ hp₁ hp
  replace hfv i := K.domain_monotone hy (hfv i)
  obtain ⟨a, s, hp', ha, hs⟩ := (forces_realizer_and hp₁.mem_right).mp hp
  have hΨ {w : K.World} (hw : y ≼ w) {c} (hc : c ∈ K.Domain w) :=
    forces_recursionFormula (q := q) (φ := φ) (fv := fv) (K.domain_monotone hw hp₁.mem_right) hc
  have h : ∀ w, y ≼ w → ∀ c ∈ K.Domain w, w ⊩[![c]|p :>ₙ fv] recursionFormula q φ := by
    have hfv' : ∀ i, (p :>ₙ fv : ℕ → K.Carrier) i ∈ K.Domain y
      | 0 => hp₁.mem_right
      | i + 1 => hfv i
    apply HeytingArithmetic.forces_of_induction hK hfv'
    · have h₀ := isZero_val hK hp₁.mem (bv := ![]) (fv := p :>ₙ fv)
      have hm := (h₀.1 0 : _ ∈ K.Domain y)
      apply (hΨ (K.rel_refl y) hm).mpr
      obtain ⟨q', hq⟩ := exists_isPair hK hp₁.mem_right hm
      use q', a, hq, computes_primrec_zero hK hp' hq h₀
      rw [val_zero_eq (fv₂ := fv)]
      exact (forces_realizer_subst hp'.mem_left (fun i ↦ i.elim0) hfv).mp ha
    · intro w hw c hc h
      replace hfv i := K.domain_monotone hw (hfv i)
      obtain ⟨q', u, hq, hu, h⟩ := (hΨ hw hc).mp h
      have h₀ := isSucc_val hK hc (fv := p :>ₙ fv)
      have hm := (h₀.1 0 : _ ∈ K.Domain w)
      apply (hΨ hw hm).mpr
      obtain ⟨q'', hq'⟩ := exists_isPair hK (K.domain_monotone hw hp₁.mem_right) hm
      obtain ⟨v, hv, h'⟩ := (forces_realizer_all hp'.mem_right).mp hs w hw c hc
      obtain ⟨u', hu', h'⟩ := ((forces_realizer_imp hv.mem_right).mp h').1 w (K.rel_refl w) u
        hu.mem_right h
      use q'', u', hq', computes_primrec_succ hK (hp'.mono hw) hq hq' h₀ hu hv hu'
      rw [val_succ_eq (fv₂ := fv)]
      exact (forces_realizer_subst hu'.mem_right (by simpa using hc) hfv).mp h'
  apply Realizes.all hK hp₁.mem
  intro w hw c p₂ hp₂
  obtain ⟨q', u, hq', hu, h⟩ := (hΨ hw hp₂.mem_right).mp (h w hw c hp₂.mem_right)
  have h₁ := (hp₂.fst hK).comp hK ((hp₁.mono hw).snd hK)
  exact ⟨u, (h₁.pair hK (hp₂.snd hK) hq').comp hK hu, forces_realizer_free.mpr h⟩

/-! ### Theories -/

@[simp]
lemma forces_realizer_emb {fv : ℕ → K.Carrier} {bv : Fin 1 → K.Carrier} {σ : Sentenceᵢ ℒₒᵣ} :
    x ⊩[bv|fv] realizer q (Rewriting.emb σ : Propositionᵢ ℒₒᵣ) ↔
      x ⊩[bv|Empty.elim] realizer q σ := by
  rw [Rewriting.emb, realizer_rew, Rew.q_emb]
  exact Forces.emb

lemma isRealizedSequent_of_mem_heytingArithmetic {σ : Sentenceᵢ ℒₒᵣ} (hσ : σ ∈ 𝗛𝗔) :
    IsRealizedSequent q 0 (some σ) := by
  rcases hσ with h | ⟨φ, -, rfl⟩
  · intro v _
    obtain ⟨e, he⟩ := IsSelfRealizing.of_mem_iPeanoMinus (q := q) h ![]
    use e
    intro K hK x z fv hv _
    obtain ⟨u, hu, h⟩ := he (bv := ![]) hK (hv 0).mem_left (fun i ↦ i.elim0)
      (hK.models_set (.inl h) x)
    exact ⟨u, hu, forces_realizer_emb.mpr h⟩
  · rw [Semiformulaᵢ.emb_univCl]
    generalize (succIndᵢ φ).fvSup + 1 = m
    induction m with
    | zero => simpa using isRealizedSequent_succIndᵢ φ
    | succ m ih =>
      rw [allClosure_fixitr]
      apply IsRealizedSequent.positiveForall
      simpa [Rewriting.shifts] using ih

lemma isRealizedSequent_of_provable {σ : Sentenceᵢ ℒₒᵣ} {n : ℕ}
    (h : 𝗛𝗔 ⊢ (realizer q σ)/[↑n]) : IsRealizedSequent q 0 (some σ) := by
  intro v _
  use KleeneIndex.term ![] v ↑n
  intro K hK x z fv hv _
  use K.val x ![] fv ↑n, computes_term hK (hv 0).mem_left (fun i ↦ i.elim0) hv ↑n
  rw [forces_realizer_emb, val_numeral]
  exact (Forces.subst₁ (stable_of_mem (fun i ↦ i.elim0) (fun i ↦ i.elim) _)).mp
    (K.sound_theory h hK x)

end Kripke.Structure

/-! ## Soundness -/

namespace Arithmetic.HeytingArithmetic

open Kripke.Structure

/-- Soundness of realizability for `𝗛𝗔` together with realized sentences.

- [TvD88] -/
theorem exists_provable_realizer {q : Bool} {Γ : ArithmeticTheoryᵢ}
    (hΓ : ∀ τ ∈ Γ, ∃ n : ℕ, 𝗛𝗔 ⊢ (realizer q τ)/[↑n]) {σ : Sentenceᵢ ℒₒᵣ} (h : 𝗛𝗔 ∪ Γ ⊢ σ) :
    ∃ n : ℕ, 𝗛𝗔 ⊢ (realizer q σ)/[↑n] := by
  have h₁ : ∀ τ ∈ 𝗛𝗔 ∪ Γ, IsRealizedSequent q 0 (some τ) := by
    rintro τ (hτ | hτ)
    · exact isRealizedSequent_of_mem_heytingArithmetic hτ
    · obtain ⟨n, hn⟩ := hΓ τ hτ
      exact isRealizedSequent_of_provable hn
  obtain ⟨⟨Δ, hΔ, d⟩⟩ := h
  let v : ℕ → ℕ := fun _ ↦ KleeneIndex.term ![] Empty.elim ‘0’
  have h₂ : ∀ φ : Propositionᵢ ℒₒᵣ, ∃ e, φ ∈ Δ.map Rewriting.emb →
      ∀ {K : Kripke.Structure.{0, 0} ℒₒᵣ}, K ⊧* 𝗛𝗔 →
        ∀ {x : K.World} {z} {fv : ℕ → K.Carrier}, (∀ i, K.Computes x (v i) z (fv i)) →
          Realizes q x e z fv φ := by
    intro φ
    by_cases hφ : φ ∈ Δ.map Rewriting.emb
    · obtain ⟨τ, hτ, rfl⟩ := Multiset.mem_map.mp hφ
      obtain ⟨e, he⟩ := h₁ τ (hΔ τ hτ) v fun _ ↦ 0
      exact ⟨e, fun _ _ hK _ _ _ hv ↦ he hK hv (by simp)⟩
    · exact ⟨0, fun h ↦ (hφ h).elim⟩
  choose ρ hρ using h₂
  obtain ⟨e, he⟩ := isRealizedSequent_of_derivation q d v ρ
  apply exists_provable_subst_numeral_of_provable_exs
  apply Theoryᵢ.complete.{0}
  intro K hK x
  obtain ⟨z, hz⟩ := K.domain_nonempty x
  obtain ⟨u, hu, h⟩ := he hK (x := x) (z := z) (fv := fun _ ↦ K.val x ![] Empty.elim ‘0’)
    (fun _ ↦ computes_term hK hz (fun i ↦ i.elim0) (fun i ↦ i.elim) _)
    fun φ hφ ↦ hρ φ hφ hK (fun _ ↦ computes_term hK hz (fun i ↦ i.elim0) (fun i ↦ i.elim) _)
  exact ⟨u, hu.mem_right, forces_realizer_emb.mp h⟩

end Arithmetic.HeytingArithmetic

end FFL.FirstOrder
