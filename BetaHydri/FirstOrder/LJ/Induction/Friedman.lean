module

public import BetaHydri.FirstOrder.LJ.Friedman
public import BetaHydri.FirstOrder.LJ.Induction.Basic

@[expose] public section
/-!
# Friedman's translation of `LJI` derivations

- [Fri78]
- [TvD88, Ch. 3]
-/

namespace FFL.FirstOrder.Arithmetic

open Rewriting LawfulSyntacticRewriting

namespace LJI

variable {𝓢 : LJI}

namespace Derivation

/-- The Friedman translation of a derivation in `𝓢`, where an empty succedent becomes `A`, if the
Friedman translation of every axiom of the base theory is provable and the induction class is
closed under the translation. -/
noncomputable def friedman
    (hT : ∀ (A : Propositionᵢ ℒₒᵣ), ∀ σ ∈ 𝓢.theory,
      0 ⊢ᴵ[𝓢] some ((σ : Propositionᵢ ℒₒᵣ)^[A]))
    (hD : ∀ (A : Semipropositionᵢ ℒₒᵣ 1) φ, 𝓢.inductionClass φ → 𝓢.inductionClass (φ^[A]))
    {Γ : LJ.Sequent ℒₒᵣ} {Ξ : LJ.Head ℒₒᵣ} :
    Γ ⊢ᴵ[𝓢]! Ξ → ∀ A : Propositionᵢ ℒₒᵣ, Γ.map (·^[A]) ⊢ᴵ[𝓢]! some (Ξ.elim A (·^[A]))
  | axm (σ := σ) h, A => (hT A σ h).some.cast (by simp) rfl
  | ind (Γ := Γ) φ hφ t d, A =>
    (ind (Γ := Γ.map (·^[A])) (φ^[Rew.bShift ▹ A]) (hD _ φ hφ) t
      ((friedman hT hD d (shift A)).cast
        (by simp [Rewriting.shifts, Multiset.map_map, Semiformulaᵢ.shift_friedman,
          Semiformulaᵢ.free_friedman])
        (by simp [Semiformulaᵢ.shift_bShift_friedman]))).cast
      (by simp [Semiformulaᵢ.subst_friedman]) (by simp [Semiformulaᵢ.subst_friedman])
  | identity R v, A => ofLJ (LJ.Derivation.eta (.rel R v ⋎ A)) |>.cast (by simp)
  | cut (φ := φ) (Γ := Γ) (Δ := Δ) (Ξ := Ξ) dφ d, A =>
    (cut (φ := φ^[A]) (Γ := Γ.map (·^[A])) (Δ := Δ.map (·^[A]))
      (Ξ := some (Ξ.elim A (·^[A]))) (friedman hT hD dφ A)
      ((friedman hT hD d A).cast (by simp))).cast (by simp)
  | contraction (Γ := Γ) (φ := φ) d, A =>
    (contraction (Γ := Γ.map (·^[A])) (φ := φ^[A])
      ((friedman hT hD d A).cast (by simp) rfl)).cast (by simp) rfl
  | weakening (Γ := Γ) (φ := φ) d, A =>
    (weakening (Γ := Γ.map (·^[A])) (φ := φ^[A]) (friedman hT hD d A)).cast (by simp) rfl
  | weakeningRight (φ := φ) d, A =>
    cutOne (φ := A) (Ξ := some (φ^[A])) (friedman hT hD d A)
      (ofLJ (LJ.Derivation.friedmanIntro A φ))
  | verum, A =>
    (positiveImply (Γ := 0) (φ := A) (ψ := A)
      ((ofLJ (LJ.Derivation.eta A)).cast (by simp))).cast (by simp) rfl
  | falsum, A => (ofLJ (LJ.Derivation.eta A)).cast (by simp)
  | positiveImply (Γ := Γ) (φ := φ) (ψ := ψ) d, A =>
    (positiveImply (Γ := Γ.map (·^[A])) (φ := φ^[A]) (ψ := ψ^[A])
      ((friedman hT hD d A).cast (by simp))).cast (by simp)
  | negativeImply (Γ := Γ) (Δ := Δ) (Ξ := Ξ) (φ := φ) (ψ := ψ) dφ dψ, A =>
    (negativeImply (Γ := Γ.map (·^[A])) (Δ := Δ.map (·^[A]))
      (Ξ := some (Ξ.elim A (·^[A]))) (φ := φ^[A]) (ψ := ψ^[A])
      (friedman hT hD dφ A) ((friedman hT hD dψ A).cast (by simp))).cast (by simp)
  | positiveAnd dφ dψ, A => positiveAnd (friedman hT hD dφ A) (friedman hT hD dψ A)
  | negativeAnd (Γ := Γ) (Ξ := Ξ) (φ := φ) (ψ := ψ) d, A =>
    (negativeAnd (Γ := Γ.map (·^[A])) (Ξ := some (Ξ.elim A (·^[A])))
      (φ := φ^[A]) (ψ := ψ^[A]) ((friedman hT hD d A).cast (by simp))).cast (by simp)
  | positiveOrLeft d, A => positiveOrLeft (friedman hT hD d A)
  | positiveOrRight d, A => positiveOrRight (friedman hT hD d A)
  | negativeOr (Γ := Γ) (Ξ := Ξ) (φ := φ) (ψ := ψ) dφ dψ, A =>
    (negativeOr (Γ := Γ.map (·^[A])) (Ξ := some (Ξ.elim A (·^[A])))
      (φ := φ^[A]) (ψ := ψ^[A])
      ((friedman hT hD dφ A).cast (by simp)) ((friedman hT hD dψ A).cast (by simp))).cast
      (by simp)
  | positiveForall (Γ := Γ) (φ := φ) d, A =>
    (positiveForall (Γ := Γ.map (·^[A])) (φ := φ^[Rew.bShift ▹ A])
      ((friedman hT hD d (shift A)).cast
        (by simp [Rewriting.shifts, Multiset.map_map, Semiformulaᵢ.shift_friedman])
        (by simp [Semiformulaᵢ.free_friedman]))).cast
  | negativeForall (Γ := Γ) (Ξ := Ξ) (φ := φ) (t := t) d, A =>
    (negativeForall (Γ := Γ.map (·^[A])) (Ξ := some (Ξ.elim A (·^[A])))
      (φ := φ^[Rew.bShift ▹ A]) (t := t)
      ((friedman hT hD d A).cast (by simp [Semiformulaᵢ.subst_friedman]))).cast (by simp)
  | positiveExists (Γ := Γ) (φ := φ) (t := t) d, A =>
    (positiveExists (Γ := Γ.map (·^[A])) (φ := φ^[Rew.bShift ▹ A]) (t := t)
      ((friedman hT hD d A).cast (by simp) (by simp [Semiformulaᵢ.subst_friedman]))).cast
      (by simp)
  | negativeExists (Γ := Γ) (Ξ := Ξ) (φ := φ) d, A =>
    (negativeExists (Γ := Γ.map (·^[A])) (Ξ := some (Ξ.elim A (·^[A])))
      (φ := φ^[Rew.bShift ▹ A])
      ((friedman hT hD d (shift A)).cast
        (by simp [Rewriting.shifts, Multiset.map_map,
          Semiformulaᵢ.shift_friedman, Semiformulaᵢ.free_friedman])
        (by cases Ξ <;> simp [LJ.Head.shift, Semiformulaᵢ.shift_friedman]))).cast (by simp)

end Derivation

/-- If the Friedman translation of every axiom of the base theory is provable and the induction
class is closed under the translation, then the Friedman translation of a derivable sequent is
derivable, where an empty succedent becomes `A`. -/
lemma Derivable.friedman
    (hT : ∀ (A : Propositionᵢ ℒₒᵣ), ∀ σ ∈ 𝓢.theory,
      0 ⊢ᴵ[𝓢] some ((σ : Propositionᵢ ℒₒᵣ)^[A]))
    (hD : ∀ (A : Semipropositionᵢ ℒₒᵣ 1) φ, 𝓢.inductionClass φ → 𝓢.inductionClass (φ^[A]))
    {Γ : LJ.Sequent ℒₒᵣ} {Ξ : LJ.Head ℒₒᵣ} (h : Γ ⊢ᴵ[𝓢] Ξ) (A : Propositionᵢ ℒₒᵣ) :
    Γ.map (·^[A]) ⊢ᴵ[𝓢] some (Ξ.elim A (·^[A])) :=
  h.map fun d ↦ d.friedman hT hD A

end LJI

end FFL.FirstOrder.Arithmetic
