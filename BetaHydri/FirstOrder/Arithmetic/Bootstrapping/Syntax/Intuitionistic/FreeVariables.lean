module

public import BetaHydri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Coding

/-!
# Coded intuitionistic sentences and their quotes

The codes of intuitionistic sentences inside a model of `𝗜𝚺₁`, and the codes of universal closures
and of the formulas obtained by exchanging free and bound variables.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable (L : Language) [L.Encodable] [L.LORDefinable]

structure IsSentenceᵢ (p : V) : Prop where
  isFormulaᵢ : IsFormulaᵢ L p
  shift_eq : shiftᵢ L p = p

noncomputable def isSentenceᵢ : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma “p. !(isSemiformulaᵢ L).sigma 0 p ∧ !(shiftᵢGraph L) p p”)
  (.mkPi “p. !(isSemiformulaᵢ L).pi 0 p ∧ ∀ q, !(shiftᵢGraph L) q p → q = p”)

variable {L}

@[grind =]
lemma isSentenceᵢ_iff {p : V} : IsSentenceᵢ L p ↔ IsFormulaᵢ L p ∧ shiftᵢ L p = p :=
  ⟨fun h ↦ ⟨h.isFormulaᵢ, h.shift_eq⟩, by
    rintro ⟨hp, h⟩
    exact ⟨hp, h⟩⟩

namespace IsSentenceᵢ

instance defined : 𝚫ᴬ₁-Predicate (IsSentenceᵢ (V := V) L) via isSentenceᵢ L := .mk <| by
  constructor
  · intro v
    simp [isSentenceᵢ, Bounding.HierarchySymbol.Semiformula.val_sigma,
      IsSemiformulaᵢ.defined.iff, shiftᵢ.defined.iff, eq_comm]
  · intro v
    simp [isSentenceᵢ, Bounding.HierarchySymbol.Semiformula.val_sigma,
      IsSemiformulaᵢ.defined.iff, shiftᵢ.defined.iff, isSentenceᵢ_iff, eq_comm]

instance definable : 𝚫ᴬ₁-Predicate (IsSentenceᵢ (V := V) L) := defined.to_definable

@[simp, grind .]
lemma quote (σ : Sentenceᵢ L) : IsSentenceᵢ L (⌜σ⌝ : V) where
  isFormulaᵢ := Sentenceᵢ.quote_isSemiformulaᵢ₀ σ
  shift_eq := by
    rw [Sentenceᵢ.quote_def, ← Semiformulaᵢ.quote_shift,
      Semiformulaᵢ.shift_eq_self_iff.mpr (Semiformulaᵢ.freeVariables_emb σ)]

lemma sound {p : ℕ} (h : IsSentenceᵢ L p) : ∃ σ : Sentenceᵢ L, ⌜σ⌝ = p := by
  obtain ⟨φ, rfl⟩ := IsSemiformulaᵢ.sound h.isFormulaᵢ
  have h₁ : Rewriting.shift φ = φ :=
    (Semiformulaᵢ.quote_inj_iff (V := ℕ)).mp <| by rw [Semiformulaᵢ.quote_shift, h.shift_eq]
  obtain ⟨σ, hσ⟩ :=
    Semiformulaᵢ.exists_emb_eq_of_freeVariables_eq_zero <| Semiformulaᵢ.shift_eq_self_iff.mp h₁
  exact ⟨σ, by rw [Sentenceᵢ.quote_def, hσ]⟩

end IsSentenceᵢ

end FFL.FirstOrder.Arithmetic.Bootstrapping

namespace FFL.FirstOrder.Semiformulaᵢ

open Arithmetic Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

variable {n : ℕ}

@[simp, grind =]
lemma quote_castLE (φ : Semipropositionᵢ L n) {n' : ℕ} (h : n ≤ n') :
    (⌜Rew.castLE h ▹ φ⌝ : V) = ⌜φ⌝ := by
  induction φ using rec' generalizing n' with
  | hRel R v =>
    rw [rew_rel, quote_rel, quote_rel]
    simp only [SemitermVec.val]
    congr 2
    funext i
    exact Semiterm.quote_castLE (v i) h
  | hAll φ ih => rw [Rewriting.app_all, quote_all, Rew.q_castLE, ih, quote_all]
  | hExs φ ih => rw [Rewriting.app_exs, quote_exs, Rew.q_castLE, ih, quote_exs]
  | _ => simp [*]

@[grind =]
lemma quote_allClosure (φ : Semipropositionᵢ L n) :
    (⌜(∀¹* φ : Propositionᵢ L)⌝ : V) = qqAlls ⌜φ⌝ ↑n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (∀¹* φ : Propositionᵢ L) = ∀¹* (∀¹ φ) from rfl]
    simpa [qqAlls_all] using ih (∀¹ φ)

@[grind =]
lemma quote_subst_fvar {m : ℕ} (φ : Semipropositionᵢ ℒₒᵣ m) :
    (⌜φ ⇜ fun i : Fin m ↦ (&↑i : SyntacticTerm ℒₒᵣ)⌝ : V) = substᵢ ℒₒᵣ (fvarVec ↑m) ⌜φ⌝ := by
  rw [quote_subst, fvarVec_val_eq]
  simp [Semiterm.typed_quote_fvar]

@[grind =]
lemma bvᵢ_quote_fixitr (χ : Propositionᵢ L) {m : ℕ} (hm : χ.fvSup ≤ m) :
    bvᵢ L (⌜(Rew.fixitr 0 m ▹ χ : Semipropositionᵢ L (0 + m))⌝ : ℕ) = χ.fvSup := by
  have hfix : ∀ k, χ.fvSup ≤ k →
      (Rew.fixitr 0 k ▹ χ : Semipropositionᵢ L (0 + k)).freeVariables = 0 := by
    intro k hk
    apply Multiset.eq_zero_of_forall_notMem
    exact mem_of_mem_freeVariables_rew (s := ∅) (fun i ↦ i.elim0) fun x hx ↦ by
      simp [Rew.fixitr_fvar, (lt_fvSup_of_mem hx).trans_le hk]
  have hcode : (⌜(Rew.fixitr 0 m ▹ χ : Semipropositionᵢ L (0 + m))⌝ : ℕ) =
      ⌜(Rew.fixitr 0 χ.fvSup ▹ χ : Semipropositionᵢ L (0 + χ.fvSup))⌝ := by
    have : (Rew.fixitr 0 m ▹ χ : Semipropositionᵢ L (0 + m)) =
        Rew.castLE (by omega : 0 + χ.fvSup ≤ 0 + m) ▹ (Rew.fixitr 0 χ.fvSup ▹ χ) := by
      rw [← TransitiveRewriting.comp_app]
      apply rew_eq_of_funEqOn (fun x ↦ x.elim0)
      intro x hx
      have h := lt_fvSup_of_mem hx
      simp [Rew.comp_app, Rew.fixitr_fvar, h, h.trans_le hm]
    rw [this, quote_castLE]
  set j := bvᵢ L (⌜(Rew.fixitr 0 m ▹ χ : Semipropositionᵢ L (0 + m))⌝ : ℕ) with hj
  have hle : j ≤ χ.fvSup := by
    have := (quote_isSemiformulaᵢ (V := ℕ)
      (Rew.fixitr 0 χ.fvSup ▹ χ : Semipropositionᵢ L (0 + χ.fvSup))).bv_le
    rw [← hcode, ← hj, zero_add, natCast_nat] at this
    -- `≤` on a model of arithmetic unfolds to `= ∨ <`.
    obtain h | h := (this : j = χ.fvSup ∨ j < χ.fvSup)
    exacts [h.le, h.le]
  apply le_antisymm hle
  obtain ⟨γ, hγ⟩ : ∃ γ : Semipropositionᵢ L j,
      (⌜γ⌝ : ℕ) = ⌜(Rew.fixitr 0 m ▹ χ : Semipropositionᵢ L (0 + m))⌝ :=
    IsSemiformulaᵢ.sound ⟨quote_isUFormulaᵢ _, Or.inl rfl⟩
  have hjm : j ≤ 0 + m := by omega
  have hcast : (Rew.castLE hjm ▹ γ : Semipropositionᵢ L (0 + m)) = Rew.fixitr 0 m ▹ χ :=
    (quote_inj_iff (V := ℕ)).mp <| by rw [quote_castLE, hγ]
  have hγfree : γ.freeVariables = 0 := by
    apply shift_eq_self_iff.mp
    apply (quote_inj_iff (V := ℕ)).mp
    rw [quote_shift, hγ, ← quote_shift, shift_eq_self_iff.mpr (hfix m hm)]
  have hχ : γ ⇜ (fun i : Fin j ↦ (&↑i : SyntacticTerm L)) = χ := by
    have : (Rew.subst fun i : Fin (0 + m) ↦ (&↑i : SyntacticTerm L)).comp (Rew.castLE hjm) =
        Rew.subst fun i : Fin j ↦ (&↑i : SyntacticTerm L) := by
      ext x <;> simp [Rew.comp_app]
    conv_rhs => rw [← subst_fixitr_fvar χ hm, ← hcast]
    unfold Rewriting.subst
    rw [← TransitiveRewriting.comp_app, this]
  have h₁ : ∀ x ∈ (γ ⇜ fun i : Fin j ↦ (&↑i : SyntacticTerm L)).freeVariables, x < j :=
    mem_of_mem_freeVariables_rew (s := {x | x < j}) (fun i x hx ↦ by
      obtain rfl : x = i := by simpa using hx
      exact i.isLt) (by simp [hγfree])
  rw [hχ] at h₁
  apply Multiset.sup_le.mpr
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
  exact h₁ x hx

end FFL.FirstOrder.Semiformulaᵢ
