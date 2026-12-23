module

public import Foundation.FirstOrder.Syntax.Intuitionistic.Rew

@[expose] public section
/-!
# Friedman's translation of intuitionistic formulas

`friedman A φ` replaces `⊥` in `φ` by `A` and each atom `P` by `P ⋎ A`, and keeps the other
constructors. Under a binder `A` is shifted.

- [Fri78]
- [TvD88, Ch. 3]
- [Vis82, 2.15]
-/

namespace FFL.FirstOrder

variable {L : Language} {ξ ξ₁ ξ₂ : Type*}

namespace Semiformulaᵢ

open Rewriting

/-- The Friedman translation `φ^A`. -/
def friedman : {n : ℕ} → Semiformulaᵢ L ξ n → Semiformulaᵢ L ξ n → Semiformulaᵢ L ξ n
  | _, A, .falsum => A
  | _, A, .rel R v => .rel R v ⋎ A
  | _, A, .and φ ψ => friedman A φ ⋏ friedman A ψ
  | _, A, .or φ ψ => friedman A φ ⋎ friedman A ψ
  | _, A, .imp φ ψ => friedman A φ 🡒 friedman A ψ
  | _, A, .all φ => ∀¹ friedman (Rew.bShift ▹ A) φ
  | _, A, .exs φ => ∃¹ friedman (Rew.bShift ▹ A) φ

variable {n : ℕ} (A : Semiformulaᵢ L ξ n)

@[simp] lemma friedman_falsum : friedman A (⊥ : Semiformulaᵢ L ξ n) = A := rfl

@[simp] lemma friedman_rel {k} (R : L.Rel k) (v : Fin k → Semiterm L ξ n) :
    friedman A (.rel R v) = .rel R v ⋎ A := rfl

@[simp] lemma friedman_and (φ ψ : Semiformulaᵢ L ξ n) :
    friedman A (φ ⋏ ψ) = friedman A φ ⋏ friedman A ψ := rfl

@[simp] lemma friedman_or (φ ψ : Semiformulaᵢ L ξ n) :
    friedman A (φ ⋎ ψ) = friedman A φ ⋎ friedman A ψ := rfl

@[simp] lemma friedman_imp (φ ψ : Semiformulaᵢ L ξ n) :
    friedman A (φ 🡒 ψ) = friedman A φ 🡒 friedman A ψ := rfl

@[simp] lemma friedman_all (φ : Semiformulaᵢ L ξ (n + 1)) :
    friedman A (∀¹ φ) = ∀¹ friedman (Rew.bShift ▹ A) φ := rfl

@[simp] lemma friedman_exs (φ : Semiformulaᵢ L ξ (n + 1)) :
    friedman A (∃¹ φ) = ∃¹ friedman (Rew.bShift ▹ A) φ := rfl

private lemma rew_q_bShift {n₁ n₂ : ℕ} (ω : Rew L ξ₁ n₁ ξ₂ n₂) (A : Semiformulaᵢ L ξ₁ n₁) :
    ω.q ▹ (Rew.bShift ▹ A) = Rew.bShift ▹ (ω ▹ A) := by
  rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]

lemma rew_friedman {n₁ n₂ : ℕ} (ω : Rew L ξ₁ n₁ ξ₂ n₂) (A φ : Semiformulaᵢ L ξ₁ n₁) :
    ω ▹ friedman A φ = friedman (ω ▹ A) (ω ▹ φ) := by
  induction φ using rec' generalizing n₂ <;> simp [rew_rel, rew_q_bShift, *]

end Semiformulaᵢ

end FFL.FirstOrder
