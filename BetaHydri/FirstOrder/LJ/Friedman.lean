module

public import BetaHydri.FirstOrder.LJ.ToClassical
public import BetaHydri.FirstOrder.Syntax.Intuitionistic.Friedman
public import Foundation.FirstOrder.LJ.Basic

@[expose] public section
/-!
# Friedman's translation of `LJ` derivations

- [Fri78]
- [TvD88, Ch. 3]
-/

namespace FFL.FirstOrder

variable {L : Language}

namespace LJ.Derivation

open Rewriting LawfulSyntacticRewriting Semiformulaᵢ

local notation "frd" => Semiformulaᵢ.friedman

/-- `A` derives the Friedman translation `φ^A` of every proposition `φ`. -/
def friedmanIntro (A : Propositionᵢ L) : (φ : Propositionᵢ L) → ⦃A⦄ ⊢ᴸᴶ¹ frd A φ
  | .rel R v => positiveOrRight (eta A)
  | ⊥ => eta A
  | φ ⋏ ψ => positiveAnd (friedmanIntro A φ) (friedmanIntro A ψ)
  | φ ⋎ ψ => positiveOrLeft (friedmanIntro A φ)
  | φ 🡒 ψ => positiveImply (friedmanIntro A ψ).weakening
  | ∀¹ φ => positiveForall <|
      (friedmanIntro (shift A) (free φ)).cast (by simp [Rewriting.shifts])
        (by simp [Semiformulaᵢ.free_friedman])
  | ∃¹ φ => positiveExists (t := &0) <|
      (friedmanIntro A (φ/[&0])).cast (by simp) (by simp [Semiformulaᵢ.subst_friedman])
  termination_by φ => φ.complexity


/-- `(φ ⋎ A) ⋏ (ψ ⋎ A)` derives `(φ ⋏ ψ) ⋎ A`. -/
def andOrDistrib (φ ψ A : Propositionᵢ L) : ⦃(φ ⋎ A) ⋏ (ψ ⋎ A)⦄ ⊢ᴸᴶ¹ (φ ⋏ ψ) ⋎ A :=
  have e₁ : ⦃φ⦄ + ⦃ψ⦄ ⊢ᴸᴶ¹ (φ ⋏ ψ) ⋎ A :=
    positiveOrLeft (positiveAnd ((eta φ).weakening (φ := ψ)).cast
      ((eta ψ).weakening (φ := φ)).cast)
  have e₂ : ⦃φ⦄ + ⦃A⦄ ⊢ᴸᴶ¹ (φ ⋏ ψ) ⋎ A := positiveOrRight ((eta A).weakening (φ := φ)).cast
  have d₁ : ⦃φ⦄ + ⦃ψ ⋎ A⦄ ⊢ᴸᴶ¹ (φ ⋏ ψ) ⋎ A := negativeOr (Γ := ⦃φ⦄) e₁ e₂
  have d₂ : ⦃ψ ⋎ A⦄ + ⦃A⦄ ⊢ᴸᴶ¹ (φ ⋏ ψ) ⋎ A :=
    positiveOrRight ((eta A).weakening (φ := ψ ⋎ A)).cast
  (negativeAnd (Γ := 0) (φ := φ ⋎ A) (ψ := ψ ⋎ A)
    ((negativeOr (Γ := ⦃ψ ⋎ A⦄) (φ := φ) (ψ := A) (d₁.cast (by abel) rfl)
      (d₂.cast (by abel) rfl)).cast (by simp; abel) rfl)).cast (by simp) rfl

/-- `(φ ⋎ A) ⋎ (ψ ⋎ A)` derives `(φ ⋎ ψ) ⋎ A`. -/
def orOrCollapse (φ ψ A : Propositionᵢ L) : ⦃(φ ⋎ A) ⋎ (ψ ⋎ A)⦄ ⊢ᴸᴶ¹ (φ ⋎ ψ) ⋎ A :=
  have a₁ : ⦃φ⦄ ⊢ᴸᴶ¹ (φ ⋎ ψ) ⋎ A := positiveOrLeft (positiveOrLeft (eta φ))
  have a₂ : ⦃ψ⦄ ⊢ᴸᴶ¹ (φ ⋎ ψ) ⋎ A := positiveOrLeft (positiveOrRight (eta ψ))
  have a₃ : ⦃A⦄ ⊢ᴸᴶ¹ (φ ⋎ ψ) ⋎ A := positiveOrRight (eta A)
  have d₁ : ⦃φ ⋎ A⦄ ⊢ᴸᴶ¹ (φ ⋎ ψ) ⋎ A :=
    (negativeOr (Γ := 0) (φ := φ) (ψ := A) (a₁.cast (by simp)) (a₃.cast (by simp))).cast
      (by simp) rfl
  have d₂ : ⦃ψ ⋎ A⦄ ⊢ᴸᴶ¹ (φ ⋎ ψ) ⋎ A :=
    (negativeOr (Γ := 0) (φ := ψ) (ψ := A) (a₂.cast (by simp)) (a₃.cast (by simp))).cast
      (by simp) rfl
  (negativeOr (Γ := 0) (φ := φ ⋎ A) (ψ := ψ ⋎ A) (d₁.cast (by simp)) (d₂.cast (by simp))).cast
    (by simp) rfl

/-- `∃ y, (φ y ⋎ A)` derives `(∃ y, φ y) ⋎ A`. -/
def exsOr (φ : Semipropositionᵢ L 1) (A : Propositionᵢ L) :
    ⦃∃¹ (φ ⋎ Rew.bShift ▹ A)⦄ ⊢ᴸᴶ¹ (∃¹ φ) ⋎ A :=
  have e₁ : ⦃free φ⦄ ⊢ᴸᴶ¹ (∃¹ shift φ) ⋎ shift A :=
    positiveOrLeft (positiveExists (t := &0) (φ := shift φ) ((eta (free φ)).cast (by simp)))
  have e₂ : ⦃shift A⦄ ⊢ᴸᴶ¹ (∃¹ shift φ) ⋎ shift A := positiveOrRight (eta (shift A))
  have e : ⦃free (φ ⋎ Rew.bShift ▹ A)⦄ ⊢ᴸᴶ¹ (∃¹ shift φ) ⋎ shift A :=
    (negativeOr (Γ := 0) (φ := free φ) (ψ := shift A) (e₁.cast (by simp)) (e₂.cast (by simp))).cast
      (by simp [Rewriting.free]) rfl
  (negativeExists (Γ := 0) (Ξ := some ((∃¹ φ) ⋎ A)) (φ := φ ⋎ Rew.bShift ▹ A)
    (e.cast (by simp) (by simp [LJ.Head.shift]))).cast (by simp) rfl

/-- The Friedman translation of a coherent proposition derives its disjunction with `A`. -/
def friedmanOfCoherent (A : Propositionᵢ L) : (φ : Propositionᵢ L) → φ.IsCoherent →
    ⦃frd A φ⦄ ⊢ᴸᴶ¹ φ ⋎ A
  | ⊥, _ => positiveOrRight (eta A)
  | .rel R v, _ => eta _
  | φ 🡒 ψ, h => by
    obtain ⟨rfl, rfl⟩ := IsCoherent.eq_verum_of_imp h
    exact positiveOrLeft ((verum.weakening (φ := A 🡒 A)).cast (by simp) rfl)
  | φ ⋏ ψ, h =>
    cutOne (andMap (friedmanOfCoherent A φ (by simp_all)) (friedmanOfCoherent A ψ (by simp_all)))
      (andOrDistrib φ ψ A)
  | φ ⋎ ψ, h =>
    cutOne (orMap (friedmanOfCoherent A φ (by simp_all)) (friedmanOfCoherent A ψ (by simp_all)))
      (orOrCollapse φ ψ A)
  | ∃¹ φ, h =>
    cutOne (exsMap (φ := frd (Rew.bShift ▹ A) φ) (ψ := φ ⋎ Rew.bShift ▹ A)
      ((friedmanOfCoherent (shift A) (free φ) (by simp_all)).cast
        (by simp [Semiformulaᵢ.free_friedman]) (by simp)))
      (exsOr φ A)
  | ∀¹ _, h => False.elim (IsCoherent.not_all h)
  termination_by φ => φ.complexity

/-- A proposition whose implications have coherent antecedents derives its Friedman
translation. -/
def friedmanOfHasCoherentAntecedents (A : Propositionᵢ L) : (φ : Propositionᵢ L) →
    φ.HasCoherentAntecedents → ⦃φ⦄ ⊢ᴸᴶ¹ frd A φ
  | ⊥, _ => falsum.weakeningRight
  | .rel R v, _ => positiveOrLeft (eta _)
  | φ ⋏ ψ, h =>
    andMap (friedmanOfHasCoherentAntecedents A φ (by simp_all))
      (friedmanOfHasCoherentAntecedents A ψ (by simp_all))
  | φ ⋎ ψ, h =>
    orMap (friedmanOfHasCoherentAntecedents A φ (by simp_all))
      (friedmanOfHasCoherentAntecedents A ψ (by simp_all))
  | φ 🡒 ψ, h =>
    have hφ : φ.IsCoherent := by simp_all
    have hψ : ψ.HasCoherentAntecedents := by simp_all
    have d₁ : ⦃φ 🡒 ψ⦄ + ⦃φ⦄ ⊢ᴸᴶ¹ frd A ψ :=
      (negativeImply (Γ := ⦃φ⦄) (Δ := 0) (Ξ := some (frd A ψ)) (φ := φ) (ψ := ψ) (eta φ)
        ((friedmanOfHasCoherentAntecedents A ψ hψ).cast (by simp))).cast
    have d₂ : ⦃φ 🡒 ψ⦄ + ⦃A⦄ ⊢ᴸᴶ¹ frd A ψ := ((friedmanIntro A ψ).weakening (φ := φ 🡒 ψ)).cast
    positiveImply <|
      (cut (Γ := ⦃frd A φ⦄) (Δ := ⦃φ 🡒 ψ⦄) (φ := φ ⋎ A) (Ξ := some (frd A ψ))
        (friedmanOfCoherent A φ hφ) (negativeOr (Γ := ⦃φ 🡒 ψ⦄) (φ := φ) (ψ := A) d₁ d₂)).cast
  | ∀¹ φ, h =>
    allMap (φ := φ) (ψ := frd (Rew.bShift ▹ A) φ)
      ((friedmanOfHasCoherentAntecedents (shift A) (free φ) (by simp_all)).cast
        (by simp) (by simp [Semiformulaᵢ.free_friedman]))
  | ∃¹ φ, h =>
    exsMap (φ := φ) (ψ := frd (Rew.bShift ▹ A) φ)
      ((friedmanOfHasCoherentAntecedents (shift A) (free φ) (by simp_all)).cast
        (by simp) (by simp [Semiformulaᵢ.free_friedman]))
  termination_by φ => φ.complexity

/-- The Friedman translation of a derivation, where an empty succedent becomes `A`. -/
def friedman {Γ : LJ.Sequent L} {Ξ : LJ.Head L} :
    Γ ⊢ᴸᴶ¹ Ξ → ∀ A : Propositionᵢ L, Γ.map (frd A) ⊢ᴸᴶ¹ some (Ξ.elim A (frd A))
  | identity R v, A => (eta (.rel R v ⋎ A)).cast (by simp)
  | cut (φ := φ) (Γ := Γ) (Δ := Δ) (Ξ := Ξ) dφ d, A =>
    (cut (φ := frd A φ) (Γ := Γ.map (frd A)) (Δ := Δ.map (frd A))
      (Ξ := some (Ξ.elim A (frd A))) (dφ.friedman A) ((d.friedman A).cast (by simp))).cast
      (by simp)
  | contraction (Γ := Γ) (φ := φ) d, A =>
    (contraction (Γ := Γ.map (frd A)) (φ := frd A φ)
      ((d.friedman A).cast (by simp) rfl)).cast (by simp) rfl
  | weakening (Γ := Γ) (φ := φ) d, A =>
    (weakening (Γ := Γ.map (frd A)) (φ := frd A φ) (d.friedman A)).cast (by simp) rfl
  | weakeningRight (φ := φ) d, A =>
    cutOne (φ := A) (Ξ := some (frd A φ)) (d.friedman A) (friedmanIntro A φ)
  | verum, A =>
    (positiveImply (Γ := 0) (φ := A) (ψ := A) ((eta A).cast (by simp))).cast (by simp) rfl
  | falsum, A => (eta A).cast (by simp)
  | positiveImply (Γ := Γ) (φ := φ) (ψ := ψ) d, A =>
    (positiveImply (Γ := Γ.map (frd A)) (φ := frd A φ) (ψ := frd A ψ)
      ((d.friedman A).cast (by simp))).cast (by simp)
  | negativeImply (Γ := Γ) (Δ := Δ) (Ξ := Ξ) (φ := φ) (ψ := ψ) dφ dψ, A =>
    (negativeImply (Γ := Γ.map (frd A)) (Δ := Δ.map (frd A))
      (Ξ := some (Ξ.elim A (frd A))) (φ := frd A φ) (ψ := frd A ψ)
      (dφ.friedman A) ((dψ.friedman A).cast (by simp))).cast (by simp)
  | positiveAnd dφ dψ, A => positiveAnd (dφ.friedman A) (dψ.friedman A)
  | negativeAnd (Γ := Γ) (Ξ := Ξ) (φ := φ) (ψ := ψ) d, A =>
    (negativeAnd (Γ := Γ.map (frd A)) (Ξ := some (Ξ.elim A (frd A)))
      (φ := frd A φ) (ψ := frd A ψ) ((d.friedman A).cast (by simp))).cast (by simp)
  | positiveOrLeft d, A => positiveOrLeft (d.friedman A)
  | positiveOrRight d, A => positiveOrRight (d.friedman A)
  | negativeOr (Γ := Γ) (Ξ := Ξ) (φ := φ) (ψ := ψ) dφ dψ, A =>
    (negativeOr (Γ := Γ.map (frd A)) (Ξ := some (Ξ.elim A (frd A)))
      (φ := frd A φ) (ψ := frd A ψ)
      ((dφ.friedman A).cast (by simp)) ((dψ.friedman A).cast (by simp))).cast (by simp)
  | positiveForall (Γ := Γ) (φ := φ) d, A =>
    (positiveForall (Γ := Γ.map (frd A)) (φ := frd (Rew.bShift ▹ A) φ)
      ((d.friedman (shift A)).cast
        (by simp [Rewriting.shifts, Multiset.map_map,
          Semiformulaᵢ.shift_friedman])
        (by simp [Semiformulaᵢ.free_friedman]))).cast
  | negativeForall (Γ := Γ) (Ξ := Ξ) (φ := φ) (t := t) d, A =>
    (negativeForall (Γ := Γ.map (frd A)) (Ξ := some (Ξ.elim A (frd A)))
      (φ := frd (Rew.bShift ▹ A) φ) (t := t)
      ((d.friedman A).cast (by simp [Semiformulaᵢ.subst_friedman]))).cast (by simp)
  | positiveExists (Γ := Γ) (φ := φ) (t := t) d, A =>
    (positiveExists (Γ := Γ.map (frd A)) (φ := frd (Rew.bShift ▹ A) φ) (t := t)
      ((d.friedman A).cast (by simp) (by simp [Semiformulaᵢ.subst_friedman]))).cast
      (by simp)
  | negativeExists (Γ := Γ) (Ξ := Ξ) (φ := φ) d, A =>
    (negativeExists (Γ := Γ.map (frd A)) (Ξ := some (Ξ.elim A (frd A)))
      (φ := frd (Rew.bShift ▹ A) φ)
      ((d.friedman (shift A)).cast
        (by simp [Rewriting.shifts, Multiset.map_map,
          Semiformulaᵢ.shift_friedman, Semiformulaᵢ.free_friedman])
        (by cases Ξ <;> simp [Head.shift, Semiformulaᵢ.shift_friedman]))).cast (by simp)

end LJ.Derivation

end FFL.FirstOrder
