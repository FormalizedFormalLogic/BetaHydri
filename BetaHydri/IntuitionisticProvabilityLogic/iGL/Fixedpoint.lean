module

public import BetaHydri.IntuitionisticProvabilityLogic.iGL.Basic
public import Mathlib.Basic.Finite.Sum

/-!
# The fixed-point theorem of `iGL`

A formula in which an atom occurs only inside boxes has a fixed point for this atom in `iGL`.

- [IdJZ05]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula Kripke Kripke.Model Kripke.Model.World

namespace Logic.iGL

universe u

variable {α : Type u}

/-! ### A single boxed atom -/

lemma box_subst_top_fixpoint (A : Formula (α ⊕ Unit)) :
    𝐢𝐆𝐋 ⊢ □(A⟦Sum.elim atom fun _ ↦ ⊤⟧) 🡘
      □(A⟦Sum.elim atom fun _ ↦ □(A⟦Sum.elim atom fun _ ↦ ⊤⟧)⟧) := by
  set T := A⟦Sum.elim atom fun _ ↦ ⊤⟧
  apply iff_valid.mpr
  intro κ M _ x
  have h₁ : ∀ z : M.World, z ⊩ □T → (z ⊩ A⟦Sum.elim atom fun _ ↦ □T⟧ ↔ z ⊩ T) := by
    intro z hz
    have h₂ : ∀ w : M.World, w ⊩ □T → w ⊩ □T 🡘 ⊤ :=
      fun w hw ↦ forces_iff.mpr fun v Rwv ↦ iff_of_true (hw.mono Rwv) forces_top
    have h₃ : ∀ w : M.World, z ⊏ w → w ⊩ □T :=
      fun w Rzw v Rwv ↦ hz v (IsTrans.trans _ _ _ Rzw Rwv)
    apply forces_subst_congr
    · rintro (a | _)
      · exact forces_iff.mpr fun _ _ ↦ Iff.rfl
      · exact h₂ z hz
    · rintro (a | _) w Rzw
      · exact forces_iff.mpr fun _ _ ↦ Iff.rfl
      · exact h₂ w (h₃ w Rzw)
  apply forces_iff.mpr
  intro y _
  constructor
  · intro hy z Ryz
    have h₂ : z ⊩ □T := fun w Rzw ↦ hy w (IsTrans.trans _ _ _ Ryz Rzw)
    exact (h₁ z h₂).mpr (hy z Ryz)
  · intro hy z
    induction z using (IsConverseWellFounded.cwf (rel := M.MRel)).induction with
    | _ z ih =>
      intro Ryz
      have h₂ : z ⊩ □T := fun w Rzw ↦ ih w Rzw (IsTrans.trans _ _ _ Ryz Rzw)
      exact (h₁ z h₂).mp (hy z Ryz)

lemma subst_box_fixpoint (B C : Formula (α ⊕ Unit)) :
    let D := B⟦Sum.elim atom fun _ ↦ □(C⟦Sum.elim atom fun _ ↦ B⟦Sum.elim atom fun _ ↦ ⊤⟧⟧)⟧
    𝐢𝐆𝐋 ⊢ D 🡘 B⟦Sum.elim atom fun _ ↦ □(C⟦Sum.elim atom fun _ ↦ D⟧)⟧ := by
  intro D
  have h₁ : ∀ E : Formula α,
      (C⟦Sum.elim (fun a ↦ #(.inl a)) fun _ ↦ B⟧)⟦Sum.elim atom fun _ ↦ E⟧ =
        C⟦Sum.elim atom fun _ ↦ B⟦Sum.elim atom fun _ ↦ E⟧⟧ := by
    intro E
    rw [subst_subst]
    congr 1
    funext a
    cases a <;> rfl
  have h₂ := box_subst_top_fixpoint (C⟦Sum.elim (fun a ↦ #(.inl a)) fun _ ↦ B⟧)
  rw [h₁, h₁] at h₂
  apply normalOf.subst_congr
  rintro (a | _)
  · exact E_intro C_id C_id
  · exact h₂

/-! ### Fixed points -/

variable [DecidableEq α]

/-- The fixed-point theorem for the formulas `B[□(C i)]`, `i : ι`. -/
private def HasFixpoints (α : Type u) [DecidableEq α] (ι : Type) : Prop :=
  ∀ (B : Formula (α ⊕ ι)) (C : ι → Formula (α ⊕ Unit)) (s : Finset α),
    (B⟦Sum.elim atom fun _ ↦ ⊥⟧).atoms ⊆ s →
    (∀ i, ((C i)⟦Sum.elim atom fun _ ↦ ⊥⟧).atoms ⊆ s) →
    ∃ D : Formula α, D.atoms ⊆ s ∧
      𝐢𝐆𝐋 ⊢ D 🡘 B⟦Sum.elim atom fun i ↦ □((C i)⟦Sum.elim atom fun _ ↦ D⟧)⟧

private lemma hasFixpoints_pempty : HasFixpoints α PEmpty := by
  intro B C s hB _
  use B⟦Sum.elim atom fun _ ↦ ⊥⟧, hB
  have h₁ : (Sum.elim atom fun i : PEmpty ↦
        □((C i)⟦Sum.elim atom fun _ ↦ B⟦Sum.elim atom fun _ ↦ ⊥⟧⟧)) =
      Sum.elim atom fun _ ↦ ⊥ := by
    congr 1
    funext i
    exact i.elim
  rw [h₁]
  exact E_intro C_id C_id

private lemma HasFixpoints.of_equiv {ι κ : Type} (e : ι ≃ κ) (ih : HasFixpoints α ι) :
    HasFixpoints α κ := by
  intro B C s hB hC
  let r : Substitution (α ⊕ κ) (α ⊕ ι) :=
    Sum.elim (fun a ↦ #(.inl a)) fun i ↦ #(.inr (e.symm i))
  have h₁ : (B⟦r⟧⟦Sum.elim atom fun _ ↦ ⊥⟧).atoms ⊆ s := by
    have h₂ : (fun b ↦ (r b)⟦Sum.elim atom fun _ ↦ (⊥ : Formula α)⟧) =
        Sum.elim atom fun _ ↦ ⊥ := by
      funext b
      cases b <;> rfl
    rwa [subst_subst, h₂]
  obtain ⟨D, hD, h⟩ := ih (B⟦r⟧) (fun i ↦ C (e i)) s h₁ fun i ↦ hC (e i)
  use D, hD
  have h₃ : (fun b ↦ (r b)⟦Sum.elim atom fun i ↦ □((C (e i))⟦Sum.elim atom fun _ ↦ D⟧)⟧) =
      Sum.elim atom fun i ↦ □((C i)⟦Sum.elim atom fun _ ↦ D⟧) := by
    funext b
    cases b <;> simp [r]
  rwa [subst_subst, h₃] at h

private lemma HasFixpoints.option {ι : Type} (ih : HasFixpoints α ι) :
    HasFixpoints α (Option ι) := by
  intro B C s hB hC
  let B' : Formula ((α ⊕ ι) ⊕ Unit) := B⟦Sum.elim (fun a ↦ #(.inl (.inl a)))
    fun o ↦ o.elim (#(.inr ())) fun i ↦ #(.inl (.inr i))⟧
  let C' : Formula ((α ⊕ ι) ⊕ Unit) :=
    (C none)⟦Sum.elim (fun a ↦ #(.inl (.inl a))) fun _ ↦ #(.inr ())⟧
  let E : Formula (α ⊕ ι) :=
    B'⟦Sum.elim atom fun _ ↦ □(C'⟦Sum.elim atom fun _ ↦ B'⟦Sum.elim atom fun _ ↦ ⊤⟧⟧)⟧
  have hE : (E⟦Sum.elim atom fun _ ↦ ⊥⟧).atoms ⊆ s := by
    have h₁ : E⟦Sum.elim atom fun _ ↦ ⊥⟧ = B⟦Sum.elim atom fun o ↦
        o.elim (□((C none)⟦Sum.elim atom fun _ ↦
          B⟦Sum.elim atom fun o ↦ o.elim ⊤ fun _ ↦ ⊥⟧⟧)) fun _ ↦ ⊥⟧ := by
      simp only [E, B', C', subst_subst]
      congr 1
      funext b
      rcases b with a | _ | i
      · rfl
      · simp only [Sum.elim_inr, Option.elim, subst_atom, subst_box, subst_subst]
        congr 2
        funext c
        rcases c with a | _
        · rfl
        · simp only [Sum.elim_inr, subst_atom, subst_subst]
          congr 1
          funext d
          rcases d with a | _ | i <;> rfl
      · rfl
    rw [h₁]
    apply atoms_subst_sumElim_subset hB
    rintro (_ | i)
    · apply atoms_subst_sumElim_subset (hC none)
      intro _
      apply atoms_subst_sumElim_subset hB
      rintro (_ | i) <;> simp
    · simp
  obtain ⟨D, hD, h⟩ := ih E (fun i ↦ C (some i)) s hE fun i ↦ hC (some i)
  use D, hD
  let σ : Substitution (α ⊕ ι) α :=
    Sum.elim atom fun i ↦ □((C (some i))⟦Sum.elim atom fun _ ↦ D⟧)
  let τ : Formula α → Substitution (α ⊕ Option ι) α := fun F ↦ Sum.elim atom fun o ↦
    □((C o)⟦Sum.elim atom fun _ ↦ o.elim F fun _ ↦ D⟧)
  have h₁ : ∀ F : Formula (α ⊕ ι),
      (B'⟦Sum.elim atom fun _ ↦ □(C'⟦Sum.elim atom fun _ ↦ F⟧)⟧)⟦σ⟧ = B⟦τ (F⟦σ⟧)⟧ := by
    intro F
    simp only [B', C', subst_subst]
    congr 1
    funext b
    rcases b with a | _ | i
    · rfl
    · change □((C none)⟦_⟧⟦σ⟧) = □((C none)⟦Sum.elim atom fun _ ↦ F⟦σ⟧⟧)
      rw [subst_subst]
      congr 2
      funext c
      cases c <;> rfl
    · rfl
  have h₂ : 𝐢𝐆𝐋 ⊢ E⟦σ⟧ 🡘 B⟦τ (E⟦σ⟧)⟧ := by
    rw [← h₁]
    exact subst (subst_box_fixpoint B' C') σ
  have h₃ : 𝐢𝐆𝐋 ⊢ B⟦τ (E⟦σ⟧)⟧ 🡘 B⟦τ D⟧ := by
    apply normalOf.subst_congr
    rintro (a | _ | i)
    · exact E_intro C_id C_id
    · apply normalOf.box_congr
      apply normalOf.subst_congr
      rintro (a | _)
      · exact E_intro C_id C_id
      · exact E_symm h
    · exact E_intro C_id C_id
  have h₄ : (Sum.elim atom fun o ↦ □((C o)⟦Sum.elim atom fun _ ↦ D⟧)) = τ D := by
    congr 1
    funext o
    cases o <;> rfl
  rw [h₄]
  exact E_trans h <| E_trans h₂ h₃

private lemma hasFixpoints (ι : Type) [Finite ι] : HasFixpoints α ι := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih => exact ih.of_equiv e
  | h_empty => exact hasFixpoints_pempty
  | h_option ih => exact ih.option

/-- `A` arises from a formula without the atom `.inr ()` by substituting boxed formulas. -/
private def IsSubstBox (A : Formula (α ⊕ Unit)) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (B : Formula (α ⊕ ι)) (C : ι → Formula (α ⊕ Unit)),
    B⟦Sum.elim (fun a ↦ #(.inl a)) fun i ↦ □(C i)⟧ = A ∧
    (B⟦Sum.elim atom fun _ ↦ ⊥⟧).atoms ⊆ (A⟦Sum.elim atom fun _ ↦ ⊥⟧).atoms ∧
    ∀ i, ((C i)⟦Sum.elim atom fun _ ↦ ⊥⟧).atoms ⊆ (A⟦Sum.elim atom fun _ ↦ ⊥⟧).atoms

private lemma IsSubstBox.binary (op : ∀ β : Type u, Formula β → Formula β → Formula β)
    (subst_op : ∀ (β γ : Type u) (s : Substitution β γ) A₁ A₂,
      (op β A₁ A₂)⟦s⟧ = op γ (A₁⟦s⟧) (A₂⟦s⟧))
    (atoms_op : ∀ (β : Type u) [DecidableEq β] (A₁ A₂ : Formula β),
      (op β A₁ A₂).atoms = A₁.atoms ∪ A₂.atoms)
    {A₁ A₂ : Formula (α ⊕ Unit)} (h₁ : IsSubstBox A₁) (h₂ : IsSubstBox A₂) :
    IsSubstBox (op _ A₁ A₂) := by
  obtain ⟨ι₁, _, B₁, C₁, e₁, hB₁, hC₁⟩ := h₁
  obtain ⟨ι₂, _, B₂, C₂, e₂, hB₂, hC₂⟩ := h₂
  let s₁ : Substitution (α ⊕ ι₁) (α ⊕ ι₁ ⊕ ι₂) :=
    Sum.elim (fun a ↦ #(.inl a)) fun i ↦ #(.inr (.inl i))
  let s₂ : Substitution (α ⊕ ι₂) (α ⊕ ι₁ ⊕ ι₂) :=
    Sum.elim (fun a ↦ #(.inl a)) fun i ↦ #(.inr (.inr i))
  use ι₁ ⊕ ι₂, inferInstance, op _ (B₁⟦s₁⟧) (B₂⟦s₂⟧), Sum.elim C₁ C₂
  rw [subst_op _ _ (Sum.elim atom _) A₁, atoms_op]
  and_intros
  · rw [subst_op, subst_subst, subst_subst, ← e₁, ← e₂]
    have h₃ : (fun b ↦ (s₁ b)⟦Sum.elim (fun a ↦ #(.inl a)) fun i ↦ □(Sum.elim C₁ C₂ i)⟧) =
        Sum.elim (fun a ↦ #(.inl a)) fun i ↦ □(C₁ i) := by
      funext b
      cases b <;> rfl
    have h₄ : (fun b ↦ (s₂ b)⟦Sum.elim (fun a ↦ #(.inl a)) fun i ↦ □(Sum.elim C₁ C₂ i)⟧) =
        Sum.elim (fun a ↦ #(.inl a)) fun i ↦ □(C₂ i) := by
      funext b
      cases b <;> rfl
    rw [h₃, h₄]
  · have h₃ : (fun b ↦ (s₁ b)⟦Sum.elim atom fun _ ↦ (⊥ : Formula α)⟧) =
        Sum.elim atom fun _ ↦ ⊥ := by
      funext b
      cases b <;> rfl
    have h₄ : (fun b ↦ (s₂ b)⟦Sum.elim atom fun _ ↦ (⊥ : Formula α)⟧) =
        Sum.elim atom fun _ ↦ ⊥ := by
      funext b
      cases b <;> rfl
    rw [subst_op, atoms_op, subst_subst, subst_subst, h₃, h₄]
    exact Finset.union_subset_union hB₁ hB₂
  · rintro (i | i)
    · exact (hC₁ i).trans Finset.subset_union_left
    · exact (hC₂ i).trans Finset.subset_union_right

private lemma isSubstBox_of_modalizedIn {A : Formula (α ⊕ Unit)} (hA : A.ModalizedIn (.inr ())) :
    IsSubstBox A := by
  induction A with
  | atom a =>
    rcases a with a | _
    · exact ⟨PEmpty, inferInstance, #(.inl a), PEmpty.elim, rfl, subset_rfl, fun i ↦ i.elim⟩
    · exact (hA rfl).elim
  | falsum => exact ⟨PEmpty, inferInstance, ⊥, PEmpty.elim, rfl, subset_rfl, fun i ↦ i.elim⟩
  | and A₁ A₂ ih₁ ih₂ =>
    exact .binary (fun _ ↦ (· ⋏ ·)) (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
      (ih₁ hA.1) (ih₂ hA.2)
  | or A₁ A₂ ih₁ ih₂ =>
    exact .binary (fun _ ↦ (· ⋎ ·)) (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
      (ih₁ hA.1) (ih₂ hA.2)
  | imp A₁ A₂ ih₁ ih₂ =>
    exact .binary (fun _ ↦ (· 🡒 ·)) (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
      (ih₁ hA.1) (ih₂ hA.2)
  | box A =>
    exact ⟨Unit, inferInstance, #(.inr ()), fun _ ↦ A, rfl, by simp, fun _ ↦ subset_rfl⟩

/-- Fixed-point theorem of `iGL`, with the designated atom as a separate sort.

- [IdJZ05]
-/
theorem exists_fixpoint_sumElim {A : Formula (α ⊕ Unit)} (hA : A.ModalizedIn (.inr ())) :
    ∃ D : Formula α, D.atoms ⊆ A.atoms.toLeft ∧ 𝐢𝐆𝐋 ⊢ D 🡘 A⟦Sum.elim atom fun _ ↦ D⟧ := by
  obtain ⟨ι, _, B, C, e, hB, hC⟩ := isSubstBox_of_modalizedIn hA
  have h₀ : (A⟦Sum.elim atom fun _ ↦ ⊥⟧).atoms = A.atoms.toLeft := atoms_subst_sumElim_bot
  rw [h₀] at hB hC
  obtain ⟨D, hD, h⟩ := hasFixpoints ι B C _ hB hC
  use D, hD
  have h₁ : A⟦Sum.elim atom fun _ ↦ D⟧ =
      B⟦Sum.elim atom fun i ↦ □((C i)⟦Sum.elim atom fun _ ↦ D⟧)⟧ := by
    rw [← e, subst_subst]
    congr 1
    funext b
    cases b <;> rfl
  rwa [h₁]

/-- Fixed-point theorem of `iGL`: a formula in which `p` occurs only inside boxes has a fixed
point for `p`.

- [IdJZ05]
-/
theorem exists_fixpoint {A : Formula α} {p : α} (hA : A.ModalizedIn p) :
    ∃ D : Formula α, D.atoms ⊆ A.atoms.erase p ∧ 𝐢𝐆𝐋 ⊢ D 🡘 A⟦Function.update atom p D⟧ := by
  let s : Substitution α (α ⊕ Unit) :=
    fun a ↦ if a = p then #(.inr ()) else #(.inl a)
  have h₁ : (A⟦s⟧).ModalizedIn (.inr ()) := by
    apply ModalizedIn.subst
    intro a
    by_cases h : a = p
    · exact .inr (h ▸ hA)
    · exact .inl (by simp [s, h])
  obtain ⟨D, hD, h⟩ := exists_fixpoint_sumElim h₁
  use D
  constructor
  · intro a ha
    replace ha := hD ha
    simp only [Finset.mem_toLeft, atoms_subst, Finset.mem_biUnion] at ha
    obtain ⟨b, hb, hab⟩ := ha
    by_cases h : b = p <;> simp_all [s]
  · have h₂ : A⟦s⟧⟦Sum.elim atom fun _ ↦ D⟧ = A⟦Function.update atom p D⟧ := by
      rw [subst_subst]
      congr 1
      funext a
      by_cases h : a = p <;> simp [s, h]
    rwa [h₂] at h

end Logic.iGL

end FFL.IntuitionisticProvabilityLogic

end
