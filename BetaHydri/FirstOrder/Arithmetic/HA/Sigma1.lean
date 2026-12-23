module

public import BetaHydri.FirstOrder.Arithmetic.HA.Basic
public import BetaHydri.FirstOrder.Arithmetic.iPeanoMinus.Decidable
public import BetaHydri.FirstOrder.Arithmetic.InductionCalculus.Eq
public import BetaHydri.FirstOrder.Syntax.Classical.ToIntuitionistic
public import BetaHydri.FirstOrder.Syntax.Intuitionistic.Friedman
public import Foundation.FirstOrder.Arithmetic.Basic.Hierarchy
public import Foundation.FirstOrder.LJ.GoedelGentzen

@[expose] public section
/-!
# Translations of `Σ₁` formulas in `𝗛𝗔`

The system `𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]` of `𝗛𝗔` moves a double negation relativized to `A` out of a
bounded universal quantifier, and derives `(φⁱ 🡒 A) 🡒 A` from the Friedman translation of the
negative translation of a `Σ₁` formula `φ`.
-/

namespace FFL.FirstOrder.Arithmetic

open Semiformulaᵢ Rewriting LawfulSyntacticRewriting InductionCalculus

namespace HeytingArithmetic

/-! ## Instances of the facts about `𝗶𝗣𝗔⁻` -/

private lemma equality_subset_theory : 𝗘𝗤ᵢ ℒₒᵣ ⊆ (𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]).theory :=
  fun σ h ↦ .equal σ h

private lemma derivable_of_provable_allClosure {k : ℕ} {φ : Semisentenceᵢ ℒₒᵣ k}
    (h : 𝗶𝗣𝗔⁻ ⊢ ∀¹* φ) (Γ : LJ.Sequent ℒₒᵣ) (w : Fin k → SyntacticTerm ℒₒᵣ) :
    Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((Rewriting.emb φ : Semipropositionᵢ ℒₒᵣ k) ⇜ w) := by
  have h' : 0 ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
      some (∀¹* (Rewriting.emb φ : Semipropositionᵢ ℒₒᵣ k)) := by
    simpa using InductionCalculus.provable_iff_derivable.mp <|
      InductionCalculus.provable_of_provable (D := fun _ ↦ True) h
  exact (h'.subst_of_allClosure w).of_empty Γ

private lemma swap_eq (v : Fin 2 → SyntacticTerm ℒₒᵣ) :
    (fun i ↦ (Rew.subst ![v 1, v 0])
      ((Rew.emb : Rew ℒₒᵣ Empty 2 ℕ 2) (![#1, #0] i))) = ![v 0, v 1] := by
  funext i
  cases i using Fin.cases <;> simp

private lemma derivable_rel_or_not_rel {k : ℕ} (r : (ℒₒᵣ).Rel k)
    (v : Fin k → SyntacticTerm ℒₒᵣ) (Γ : LJ.Sequent ℒₒᵣ) :
    Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (rel r v ⋎ ∼rel r v) := by
  cases r with
  | eq =>
    rw [show v = ![v 0, v 1] from Matrix.fun_eq_vec_two v]
    change Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
        some (rel Language.Eq.eq ![v 0, v 1] ⋎ ∼rel Language.Eq.eq ![v 0, v 1])
    have := derivable_of_provable_allClosure (k := 2) (φ := ᵢ“y x. x = y ∨ ¬x = y”)
      (by simp [allClosure_succ]) Γ
      ![v 1, v 0]
    simpa [Rewriting.subst, rew_rel, swap_eq] using this
  | lt =>
    rw [show v = ![v 0, v 1] from Matrix.fun_eq_vec_two v]
    change Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
        some (rel Language.LT.lt ![v 0, v 1] ⋎ ∼rel Language.LT.lt ![v 0, v 1])
    have := derivable_of_provable_allClosure (k := 2) (φ := ᵢ“y x. x < y ∨ ¬x < y”)
      (by simp [allClosure_succ]) Γ
      ![v 1, v 0]
    simpa [Rewriting.subst, rew_rel, swap_eq] using this

private lemma derivable_not_lt_zero (t : SyntacticTerm ℒₒᵣ) (Γ : LJ.Sequent ℒₒᵣ) :
    Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (∼ᵢ“!!t < 0”) := by
  have := derivable_of_provable_allClosure (k := 1) (φ := ᵢ“x. ¬x < 0”)
    (by simp [allClosure_succ]) Γ ![t]
  simpa [Rewriting.subst, rew_rel, Matrix.fun_eq_vec_two] using this

private lemma derivable_lt_succ_self (t : SyntacticTerm ℒₒᵣ) (Γ : LJ.Sequent ℒₒᵣ) :
    Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ᵢ“!!t < !!t + 1” := by
  have := derivable_of_provable_allClosure (k := 1) (φ := ᵢ“x. x < x + 1”)
    (by simp [allClosure_succ]) Γ ![t]
  simpa [Rewriting.subst, rew_rel, Matrix.fun_eq_vec_two] using this

private lemma derivable_lt_succ_of_lt (t u : SyntacticTerm ℒₒᵣ) (Γ : LJ.Sequent ℒₒᵣ) :
    Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((ᵢ“!!t < !!u” : Propositionᵢ ℒₒᵣ) 🡒 ᵢ“!!t < !!u + 1”) := by
  have := derivable_of_provable_allClosure (k := 2) (φ := ᵢ“u x. x < u → x < u + 1”)
    (by simp [allClosure_succ]) Γ ![u, t]
  simpa [Rewriting.subst, rew_rel, Matrix.fun_eq_vec_two] using this

private lemma derivable_lt_or_eq_of_lt_succ (t u : SyntacticTerm ℒₒᵣ) (Γ : LJ.Sequent ℒₒᵣ) :
    Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
        some ((ᵢ“!!t < !!u + 1” : Propositionᵢ ℒₒᵣ) 🡒 ᵢ“!!t < !!u ∨ !!t = !!u”) := by
  have := derivable_of_provable_allClosure (k := 2) (φ := ᵢ“u x. x < u + 1 → x < u ∨ x = u”)
    (by simp [allClosure_succ])
    Γ ![u, t]
  simpa [Rewriting.subst, rew_rel, Matrix.fun_eq_vec_two] using this

/-! ## Bounded universal quantifiers -/

/-- The matrix of the universal quantifier bounded by `t`. -/
private abbrev bounded (t : SyntacticTerm ℒₒᵣ) (ψ : Semipropositionᵢ ℒₒᵣ 1) :
    Semipropositionᵢ ℒₒᵣ 1 :=
  ᵢ“x. x < !!(Rew.bShift t)” 🡒 ψ

@[simp, grind =]
private lemma free_bounded (t : SyntacticTerm ℒₒᵣ) (ψ : Semipropositionᵢ ℒₒᵣ 1) :
    free (bounded t ψ) = ᵢ“&0 < !!(Rew.shift t)” 🡒 free ψ := by
  have e : (Rew.free : Rew ℒₒᵣ ℕ 1 ℕ 0) (Rew.bShift t) = Rew.shift t := by
    rw [← Rew.comp_app, Rew.bShift_free_eq_shift]
  simp [bounded, rew_rel, Matrix.fun_eq_vec_two, e]

@[simp, grind =]
private lemma subst_bounded (t s : SyntacticTerm ℒₒᵣ) (ψ : Semipropositionᵢ ℒₒᵣ 1) :
    (bounded t ψ)/[s] = ᵢ“!!s < !!t” 🡒 ψ/[s] := by
  simp [bounded, Rewriting.subst, rew_rel, Matrix.fun_eq_vec_two]

@[simp, grind =]
private lemma shift_bounded (t : SyntacticTerm ℒₒᵣ) (ψ : Semipropositionᵢ ℒₒᵣ 1) :
    shift (bounded t ψ) = bounded (Rew.shift t) (shift ψ) := by
  have e : (Rew.shift : Rew ℒₒᵣ ℕ 1 ℕ 1) (Rew.bShift t) = Rew.bShift (Rew.shift t) := by
    rw [← Rew.q_shift, Rew.q_comp_bShift_app]
  simp [bounded, rew_rel, Matrix.fun_eq_vec_two, e]

variable (φ : Semipropositionᵢ ℒₒᵣ 1) (A : Propositionᵢ ℒₒᵣ)

private abbrev hyp (t : SyntacticTerm ℒₒᵣ) : Propositionᵢ ℒₒᵣ :=
  ∀¹ bounded t ((φ 🡒 Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A)

private abbrev ballDN (t : SyntacticTerm ℒₒᵣ) : Propositionᵢ ℒₒᵣ :=
  hyp φ A t 🡒 ((∀¹ bounded t φ) 🡒 A) 🡒 A

private lemma derivable_ballDN_zero : 0 ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (ballDN φ A ‘0’) := by
  refine .imply_intro <| .imply_intro <| .mp (φ := ∀¹ bounded ‘0’ φ)
    (.of_mem (Multiset.mem_add.mpr (.inr (by simp)))) ?_
  refine .all_intro ?_
  rw [free_bounded]
  refine .imply_intro <| .trans_lj (φ := ⊥) ?_ LJ.Derivation.falsum.weakeningRight
  refine .mp (φ := ᵢ“&0 < 0”) ?_ (.of_mem (Multiset.mem_add.mpr (.inr (by simp))))
  simpa [neg_def] using derivable_not_lt_zero &0 _

private lemma derivable_ballDN_succ (a : SyntacticTerm ℒₒᵣ) :
    ⦃ballDN φ A a⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (ballDN φ A ‘!!a + 1’) := by
  refine .imply_intro <| .imply_intro ?_
  set Γ : LJ.Sequent ℒₒᵣ := ⦃ballDN φ A a⦄ + ⦃hyp φ A ‘!!a + 1’⦄ +
    ⦃(∀¹ bounded ‘!!a + 1’ φ) 🡒 A⦄ with hΓ
  have hH : Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (hyp φ A ‘!!a + 1’) := .of_mem (by simp [hΓ])
  have hK : Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
      some ((∀¹ bounded ‘!!a + 1’ φ) 🡒 A) := .of_mem (by simp [hΓ])
  have hB : Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (ballDN φ A a) := .of_mem (by simp [hΓ])
  have hHa : Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (hyp φ A a) := by
    refine .all_intro ?_
    rw [free_bounded]
    refine .imply_intro ?_
    have h := (hH.shift.weaken ⦃ᵢ“&0 < !!(Rew.shift a)”⦄)
    rw [LJ.Head.shift_some, hyp, Rewriting.app_all, Rew.q_shift] at h
    have h := h.all_elim &0
    rw [app_subst_fbar_zero_comp_shift_eq_free, free_bounded] at h
    rw [show Rew.shift ‘!!a + 1’ = ‘!!(Rew.shift a) + 1’ by simp] at h
    refine h.mp ?_
    refine .mp (derivable_lt_succ_of_lt &0 (Rew.shift a) _)
      (.of_mem (Multiset.mem_add.mpr (.inr (by simp))))
  refine (hB.mp hHa).mp <| .imply_intro ?_
  have hna : Γ + ⦃∀¹ bounded a φ⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((φ/[a] 🡒 A) 🡒 A) := by
    have h := (hH.weaken ⦃∀¹ bounded a φ⦄).all_elim a
    rw [subst_bounded] at h
    simpa [Rewriting.subst, ← TransitiveRewriting.comp_app, Rew.subst_comp_bShift_eq_id]
      using h.mp (derivable_lt_succ_self a _)
  refine hna.mp <| .imply_intro <| .mp (hK.weaken _ |>.weaken _) <| .all_intro ?_
  rw [free_bounded]
  refine .imply_intro ?_
  set Δ : LJ.Sequent ℒₒᵣ := (Γ + ⦃∀¹ bounded a φ⦄ + ⦃φ/[a]⦄)⁺ +
    ⦃ᵢ“&0 < !!(Rew.shift ‘!!a + 1’)”⦄ with hΔ
  have hlt : Δ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ᵢ“&0 < !!(Rew.shift a) + 1” :=
    .of_mem (by simp [hΔ, Matrix.fun_eq_vec_two])
  have hL : Δ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (∀¹ bounded (Rew.shift a) (shift φ)) := by
    refine .of_mem (Multiset.mem_add.mpr (.inl ?_))
    exact Multiset.mem_map.mpr ⟨∀¹ bounded a φ, by simp, by
      rw [Rewriting.app_all, Rew.q_shift, shift_bounded]⟩
  have ha : Δ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (shift (φ/[a])) :=
    .of_mem (Multiset.mem_add.mpr (.inl (Multiset.mem_map_of_mem _ (by simp))))
  refine .or_elim ((derivable_lt_or_eq_of_lt_succ &0 (Rew.shift a) _).mp hlt) ?_ ?_
  · have h := (hL.weaken ⦃ᵢ“&0 < !!(Rew.shift a)”⦄).all_elim &0
    rw [subst_bounded, app_subst_fbar_zero_comp_shift_eq_free] at h
    exact h.mp (.of_mem (Multiset.mem_add.mpr (.inr (by simp))))
  · have e : shift (φ/[a]) = (shift φ)/[Rew.shift a] := by
      have e' : (Rew.shift : Rew ℒₒᵣ ℕ 0 ℕ 0).comp (Rew.subst ![a]) =
          (Rew.subst ![Rew.shift a]).comp Rew.shift := by
        ext x
        · simp [Rew.comp_app]
        · simp [Rew.comp_app]
      simp only [Rewriting.shift, Rewriting.subst, ← TransitiveRewriting.comp_app, e']
    rw [← app_subst_fbar_zero_comp_shift_eq_free]
    rw [e] at ha
    refine Derivable.replace equality_subset_theory (ω₁ := Rew.subst ![Rew.shift a])
      (ω₂ := Rew.subst ![&0]) (fun i ↦ ?_) (fun x ↦ ?_) _ (ha.weaken _)
    · have h : Δ + ⦃ᵢ“&0 = !!(Rew.shift a)”⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
        some ᵢ“&0 = !!(Rew.shift a)” :=
        .assumption _ _
      simpa [Fin.eq_zero i] using h.eq_symm equality_subset_theory
    · simpa using derivable_eq_refl equality_subset_theory _ &x

/-- The induction formula whose instance at `t` is `ballDN φ A t`. -/
private abbrev ballDNFormula : Semipropositionᵢ ℒₒᵣ 1 :=
  (∀¹ (ᵢ“x u. x < u” 🡒 (φ ⇜ ![#0] 🡒 A ⇜ ![]) 🡒 A ⇜ ![])) 🡒
    ((∀¹ (ᵢ“x u. x < u” 🡒 φ ⇜ ![#0])) 🡒 A ⇜ ![]) 🡒 A ⇜ ![]

@[simp, grind =]
private lemma subst_ballDNFormula (s : SyntacticTerm ℒₒᵣ) :
    (ballDNFormula φ A)/[s] = ballDN φ A s := by
  have e₁ : (Rew.subst ![s]).q.comp (Rew.subst ![#0]) = (Rew.id : Rew ℒₒᵣ ℕ 1 ℕ 1) := by
    ext x
    · simp [Rew.comp_app]
    · simp [Rew.comp_app]
  have e₂ : (Rew.subst ![s]).q.comp (Rew.subst ![]) = (Rew.bShift : Rew ℒₒᵣ ℕ 0 ℕ 1) := by
    ext x
    · exact x.elim0
    · simp [Rew.comp_app]
  have e₃ : (Rew.subst ![s]).comp (Rew.subst ![]) = (Rew.id : Rew ℒₒᵣ ℕ 0 ℕ 0) := by
    ext x
    · exact x.elim0
    · simp [Rew.comp_app]
  have e₄ : (Rew.subst ![s]).q #1 = Rew.bShift s := by
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl, Rew.q_bvar_succ]
    simp
  simp [ballDNFormula, ballDN, hyp, bounded, Rewriting.subst, ← TransitiveRewriting.comp_app, e₁,
    e₂, e₃, e₄, rew_rel, Matrix.fun_eq_vec_two]

@[simp, grind =]
private lemma shift_ballDNFormula :
    shift (ballDNFormula φ A) = ballDNFormula (shift φ) (shift A) := by
  have e₁ : (Rew.shift : Rew ℒₒᵣ ℕ 2 ℕ 2).comp (Rew.subst ![#0]) =
      (Rew.subst ![#0]).comp Rew.shift := by
    ext x
    · simp [Rew.comp_app]
    · simp [Rew.comp_app]
  have e₂ : (Rew.shift : Rew ℒₒᵣ ℕ 2 ℕ 2).comp (Rew.subst ![]) =
      (Rew.subst ![]).comp Rew.shift := by
    ext x
    · exact x.elim0
    · simp [Rew.comp_app]
  have e₃ : (Rew.shift : Rew ℒₒᵣ ℕ 1 ℕ 1).comp (Rew.subst ![]) =
      (Rew.subst ![]).comp (Rew.shift : Rew ℒₒᵣ ℕ 0 ℕ 0) := by
    ext x
    · exact x.elim0
    · simp [Rew.comp_app]
  simp [ballDNFormula, Rewriting.shift, Rewriting.subst, ← TransitiveRewriting.comp_app, e₁, e₂,
    e₃, rew_rel, Matrix.fun_eq_vec_two]

private lemma derivable_ballDN (t : SyntacticTerm ℒₒᵣ) :
    0 ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (ballDN φ A t) := by
  have step : (0 : LJ.Sequent ℒₒᵣ)⁺ + ⦃free (ballDNFormula φ A)⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
      some ((shift (ballDNFormula φ A))/[‘&0 + 1’]) := by
    rw [← app_subst_fbar_zero_comp_shift_eq_free, shift_ballDNFormula, subst_ballDNFormula,
      subst_ballDNFormula]
    simpa using derivable_ballDN_succ (shift φ) (shift A) &0
  have base : (0 : LJ.Sequent ℒₒᵣ) ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
      some ((ballDNFormula φ A)/[‘0’]) := by
    rw [subst_ballDNFormula]
    exact derivable_ballDN_zero φ A
  obtain ⟨d₀⟩ := base
  obtain ⟨d⟩ := step
  rw [← subst_ballDNFormula]
  exact ⟨.ind _ trivial t d₀ d⟩

/-- `𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]` derives the double negation relativized to `A` of `∀ x < t, φ x` from
`∀ x < t, (φ x 🡒 A) 🡒 A`.

- [TvD88] -/
theorem derivable_ball_dn (φ : Semipropositionᵢ ℒₒᵣ 1) (A : Propositionᵢ ℒₒᵣ)
    (t : SyntacticTerm ℒₒᵣ) :
    ⦃∀¹ (ᵢ“x. x < !!(Rew.bShift t)” 🡒 (φ 🡒 Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A)⦄
      ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
      some (((∀¹ (ᵢ“x. x < !!(Rew.bShift t)” 🡒 φ)) 🡒 A) 🡒 A) :=
  ((derivable_ballDN φ A t).of_empty _).mp (.of_mem (by simp))

/-! ## `Σ₁` formulas -/

private lemma derivable_dn_of_friedman_rel {k : ℕ} (r : (ℒₒᵣ).Rel k)
    (v : Fin k → SyntacticTerm ℒₒᵣ) (A : Propositionᵢ ℒₒᵣ) :
    ⦃((rel r v ⋎ A) 🡒 A) 🡒 A⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((rel r v 🡒 A) 🡒 A) := by
  refine .imply_intro <| .mp (φ := (rel r v ⋎ A) 🡒 A)
    (.of_mem (Multiset.mem_add.mpr (.inl (by simp)))) <| .imply_intro ?_
  refine .or_elim (.of_mem (Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _)))) ?_
    (.assumption _ _)
  refine .mp (φ := rel r v) (.of_mem ?_) (.assumption _ _)
  simp

private lemma derivable_dn_of_friedman_nrel {k : ℕ} (r : (ℒₒᵣ).Rel k)
    (v : Fin k → SyntacticTerm ℒₒᵣ) (A : Propositionᵢ ℒₒᵣ) :
    ⦃(rel r v ⋎ A) 🡒 A⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((∼rel r v 🡒 A) 🡒 A) := by
  refine .imply_intro <| .or_elim (derivable_rel_or_not_rel r v _) ?_ ?_
  · refine .mp (φ := rel r v ⋎ A) (.of_mem ?_) (.or_intro_left (.assumption _ _))
    simp
  · refine .mp (φ := ∼rel r v) (.of_mem ?_) (.assumption _ _)
    simp

private lemma derivable_dn_of_friedman_and {X Y φ ψ A : Propositionᵢ ℒₒᵣ}
    (hφ : ⦃X⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((φ 🡒 A) 🡒 A))
    (hψ : ⦃Y⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((ψ 🡒 A) 🡒 A)) :
    ⦃X ⋏ Y⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((φ ⋏ ψ 🡒 A) 🡒 A) := by
  refine .imply_intro ?_
  have hX : ⦃X ⋏ Y⦄ + ⦃φ ⋏ ψ 🡒 A⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (X ⋏ Y) :=
    .of_mem (Multiset.mem_add.mpr (.inl (by simp)))
  refine .mp (hX.and_left.cutOne hφ) <| .imply_intro ?_
  refine .mp ((hX.and_right.weaken _).cutOne hψ) <| .imply_intro ?_
  refine .mp (φ := φ ⋏ ψ) (.of_mem (by simp)) <| .and_intro (.of_mem ?_) (.assumption _ _)
  simp

private lemma derivable_dn_of_friedman_or {X Y φ ψ A : Propositionᵢ ℒₒᵣ}
    (hφ : ⦃X⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((φ 🡒 A) 🡒 A))
    (hψ : ⦃Y⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((ψ 🡒 A) 🡒 A)) :
    ⦃(X 🡒 A) ⋏ (Y 🡒 A) 🡒 A⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((φ ⋎ ψ 🡒 A) 🡒 A) := by
  refine .imply_intro <| .mp (φ := (X 🡒 A) ⋏ (Y 🡒 A))
    (.of_mem (Multiset.mem_add.mpr (.inl (by simp)))) <| .and_intro ?_ ?_
  · refine .imply_intro <| .mp ((Derivable.assumption _ _).cutOne hφ) <| .imply_intro ?_
    refine .mp (φ := φ ⋎ ψ) (.of_mem ?_) (.or_intro_left (.assumption _ _))
    simp
  · refine .imply_intro <| .mp ((Derivable.assumption _ _).cutOne hψ) <| .imply_intro ?_
    refine .mp (φ := φ ⋎ ψ) (.of_mem ?_) (.or_intro_right (.assumption _ _))
    simp

private lemma derivable_dn_of_friedman_exs {φ : Semipropositionᵢ ℒₒᵣ 1}
    {X : Semipropositionᵢ ℒₒᵣ 1} {A : Propositionᵢ ℒₒᵣ}
    (h : ⦃(free X)⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((free φ 🡒 shift A) 🡒 shift A)) :
    ⦃∀¹ (X 🡒 Rew.bShift ▹ A) 🡒 A⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((∃¹ φ 🡒 A) 🡒 A) := by
  refine .imply_intro <| .mp (φ := ∀¹ (X 🡒 Rew.bShift ▹ A))
    (.of_mem (Multiset.mem_add.mpr (.inl (by simp)))) <| .all_intro ?_
  simp only [LogicalConnective.HomClass.map_imply, free_bShift]
  refine .imply_intro <| .mp ((Derivable.assumption _ _).cutOne h) <| .imply_intro ?_
  refine .mp (φ := shift (∃¹ φ)) (.of_mem ?_) <| by
    rw [Rewriting.app_exs, Rew.q_shift]
    exact .exs_intro &0 <| by
      rw [app_subst_fbar_zero_comp_shift_eq_free]
      exact .assumption _ _
  refine Multiset.mem_add.mpr (.inl <| Multiset.mem_add.mpr (.inl ?_))
  exact Multiset.mem_map.mpr ⟨∃¹ φ 🡒 A, by simp, by simp⟩

private lemma derivable_dn_of_friedman_ball {θ X : Semipropositionᵢ ℒₒᵣ 1}
    {A : Propositionᵢ ℒₒᵣ} {s : SyntacticTerm ℒₒᵣ}
    (h : ⦃(free X)⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((free θ 🡒 shift A) 🡒 shift A)) :
    ⦃∀¹ ((((ᵢ“x. x < !!(Rew.bShift s)” ⋎ Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A) ⋏
      (X 🡒 Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A)⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
        some ((∀¹ (∼ᵢ“x. x < !!(Rew.bShift s)” ⋎ θ) 🡒 A) 🡒 A) := by
  set χ : Propositionᵢ ℒₒᵣ :=
    ∀¹ ((((ᵢ“x. x < !!(Rew.bShift s)” ⋎ Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A) ⋏
      (X 🡒 Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A) with hχ
  refine .imply_intro ?_
  set Γ : LJ.Sequent ℒₒᵣ := ⦃χ⦄ + ⦃∀¹ (∼ᵢ“x. x < !!(Rew.bShift s)” ⋎ θ) 🡒 A⦄ with hΓ
  have hH : Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (hyp θ A s) := by
    refine .all_intro ?_
    rw [free_bounded]
    simp only [LogicalConnective.HomClass.map_imply, free_bShift]
    refine .imply_intro <| .imply_intro ?_
    set Δ : LJ.Sequent ℒₒᵣ :=
      Γ⁺ + ⦃ᵢ“&0 < !!(Rew.shift s)”⦄ + ⦃free θ 🡒 shift A⦄ with hΔ
    have hχ' : Δ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (shift χ) :=
      .of_mem (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
        (Multiset.mem_map_of_mem _ (by simp [hΓ]))))))
    rw [hχ, Rewriting.app_all, Rew.q_shift] at hχ'
    have hbody := hχ'.all_elim &0
    rw [app_subst_fbar_zero_comp_shift_eq_free] at hbody
    have e : (Rew.free : Rew ℒₒᵣ ℕ 1 ℕ 0) (Rew.bShift s) = Rew.shift s := by
      rw [← Rew.comp_app, Rew.bShift_free_eq_shift]
    simp only [LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_and,
      LogicalConnective.HomClass.map_or, free_bShift] at hbody
    refine hbody.mp <| .and_intro (.imply_intro ?_) (.imply_intro ?_)
    · refine .mp (.assumption _ _) <| .or_intro_left <| .of_mem ?_
      simp [hΔ, rew_rel, Matrix.fun_eq_vec_two, e]
    · refine .mp ((Derivable.assumption _ _).cutOne h) (.of_mem ?_)
      simp [hΔ]
  have hL : Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((∀¹ bounded s θ 🡒 A) 🡒 A) :=
    hH.cutOne (derivable_ball_dn θ A s)
  refine hL.mp <| .imply_intro <| .mp (φ := ∀¹ (∼ᵢ“x. x < !!(Rew.bShift s)” ⋎ θ))
    (.of_mem (Multiset.mem_add.mpr (.inl (by simp [hΓ])))) <| .all_intro ?_
  have e : free (∼(ᵢ“x. x < !!(Rew.bShift s)” : Semipropositionᵢ ℒₒᵣ 1) ⋎ θ) =
      ∼ᵢ“&0 < !!(Rew.shift s)” ⋎ free θ := by
    have e : (Rew.free : Rew ℒₒᵣ ℕ 1 ℕ 0) (Rew.bShift s) = Rew.shift s := by
      rw [← Rew.comp_app, Rew.bShift_free_eq_shift]
    simp [rew_rel, Matrix.fun_eq_vec_two, e]
  rw [e]
  refine .or_elim (derivable_rel_or_not_rel Language.LT.lt ![&0, Rew.shift s] _) ?_
    (.or_intro_left (.assumption _ _))
  refine .or_intro_right ?_
  have hb : (Γ + ⦃∀¹ bounded s θ⦄)⁺ + ⦃ᵢ“&0 < !!(Rew.shift s)”⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
      some (∀¹ bounded (Rew.shift s) (shift θ)) := by
    refine .of_mem (Multiset.mem_add.mpr (.inl ?_))
    exact Multiset.mem_map.mpr ⟨∀¹ bounded s θ, by simp, by
      rw [Rewriting.app_all, Rew.q_shift, shift_bounded]⟩
  have hb' := hb.all_elim &0
  rw [subst_bounded, app_subst_fbar_zero_comp_shift_eq_free] at hb'
  exact hb'.mp (.assumption _ _)

private lemma derivable_dn_of_friedman_rew {n : ℕ} {φ : ArithmeticSemiproposition n}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) (ω : Rew ℒₒᵣ ℕ n ℕ 0) (A : Propositionᵢ ℒₒᵣ) :
    ⦃(ω ▹ φ)ᴺ^[A]⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (((ω ▹ φ)ⁱ 🡒 A) 🡒 A) := by
  revert ω A
  induction hφ using Bounding.Hierarchy.sigma₁_induction with
  | verum n =>
    intro ω A
    refine .imply_intro <| .mp (φ := ⊤) (.of_mem (Multiset.mem_add.mpr (.inr (by simp)))) ?_
    exact .of_empty ⟨.verum⟩ _
  | falsum n =>
    intro ω A
    exact .imply_intro <| .of_mem (Multiset.mem_add.mpr (.inl (by simp)))
  | rel n k r v =>
    intro ω A
    simpa [Semiformula.rew_rel, neg_def] using derivable_dn_of_friedman_rel r (ω ∘ v) A
  | nrel n k r v =>
    intro ω A
    simpa [Semiformula.rew_nrel, neg_def] using derivable_dn_of_friedman_nrel r (ω ∘ v) A
  | and n φ ψ _ _ ihφ ihψ =>
    intro ω A
    simpa using derivable_dn_of_friedman_and (ihφ ω A) (ihψ ω A)
  | or n φ ψ _ _ ihφ ihψ =>
    intro ω A
    simpa [neg_def] using derivable_dn_of_friedman_or (ihφ ω A) (ihψ ω A)
  | ball R hR n t φ _ ih =>
    intro ω A
    change R ∈ ({Semiformula.Operator.LT.lt} : Set (Semiformula.Operator ℒₒᵣ 2)) at hR
    obtain rfl := Set.mem_singleton_iff.mp hR
    have h := derivable_dn_of_friedman_ball (θ := (ω.q ▹ φ)ⁱ)
      (X := (ω.q ▹ φ)ᴺ^[Rew.bShift ▹ A]) (A := A) (s := ω t) <| by
        simpa [free, ← TransitiveRewriting.comp_app, free_friedmanTranslation,
          Semiformula.rew_doubleNegation, Semiformula.toIntuitionistic_rew,
          Rew.bShift_free_eq_shift, Semiformulaᵢ.rew_friedmanTranslation]
          using ih (Rew.free.comp ω.q) (shift A)
    simpa [Semiformula.ball_eq, Semiformula.imp_eq, Semiformula.Operator.lt_def,
      Semiformula.rew_rel, Semiformula.rew_nrel, Matrix.fun_eq_vec_two, neg_def] using h
  | exs n φ _ ih =>
    intro ω A
    have h := derivable_dn_of_friedman_exs (φ := (ω.q ▹ φ)ⁱ)
      (X := (ω.q ▹ φ)ᴺ^[Rew.bShift ▹ A]) (A := A) <| by
        simpa [free, ← TransitiveRewriting.comp_app, free_friedmanTranslation,
          Semiformula.rew_doubleNegation, Semiformula.toIntuitionistic_rew,
          Rew.bShift_free_eq_shift, Semiformulaᵢ.rew_friedmanTranslation]
          using ih (Rew.free.comp ω.q) (shift A)
    simpa [neg_def] using h
  | operator R hR n t =>
    intro ω A
    change R ∈ ({Semiformula.Operator.LT.lt} : Set (Semiformula.Operator ℒₒᵣ 2)) at hR
    obtain rfl := Set.mem_singleton_iff.mp hR
    simpa [Semiformula.Operator.lt_def, Semiformula.rew_rel, neg_def]
      using derivable_dn_of_friedman_rel Language.LT.lt (ω ∘ ![#0, Rew.bShift t]) A

/-- For a `Σ₁` formula `φ`, `𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]` derives `(φⁱ 🡒 A) 🡒 A` from the Friedman
translation of the negative translation of `φ`.

- [Fri78]
- [TvD88] -/
theorem derivable_dn_of_friedman {φ : ArithmeticProposition}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) (A : Propositionᵢ ℒₒᵣ) :
    ⦃φᴺ^[A]⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((φⁱ 🡒 A) 🡒 A) := by
  simpa using derivable_dn_of_friedman_rew hφ Rew.id A

end HeytingArithmetic

end FFL.FirstOrder.Arithmetic
