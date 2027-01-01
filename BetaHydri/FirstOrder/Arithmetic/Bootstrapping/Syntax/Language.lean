module

public import BetaHydri.Syntax.Predicate.Language
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Language

@[expose] public section
/-!
# Arithmetized sums of languages and the language of a single predicate symbol
-/

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open Encodable

variable (L S : Language) [L.Encodable] [L.LORDefinable] [S.Encodable] [S.LORDefinable]

instance : (L.add S).LORDefinable where
  func := .mkSigma
    “k c. ∃ d <⁺ c, (c = 2 * d ∧ !L.isFunc.val k d) ∨ (c = 2 * d + 1 ∧ !S.isFunc.val k d)”
  rel := .mkSigma
    “k c. ∃ d <⁺ c, (c = 2 * d ∧ !L.isRel.val k d) ∨ (c = 2 * d + 1 ∧ !S.isRel.val k d)”
  func_iff {k c} := by
    have h : c ∈ Set.range (encode : (L.add S).Func k → ℕ) ↔
        ∃ d ≤ c, c = 2 * d ∧ d ∈ Set.range (encode : L.Func k → ℕ) ∨
          c = 2 * d + 1 ∧ d ∈ Set.range (encode : S.Func k → ℕ) := by
      constructor
      · rintro ⟨f | f, rfl⟩
        · exact ⟨encode f, Nat.le_mul_of_pos_left _ two_pos, .inl ⟨rfl, f, rfl⟩⟩
        · exact ⟨encode f, Nat.le_succ_of_le <| Nat.le_mul_of_pos_left _ two_pos,
            .inr ⟨rfl, f, rfl⟩⟩
      · rintro ⟨d, -, ⟨rfl, f, rfl⟩ | ⟨rfl, f, rfl⟩⟩
        · exact ⟨.inl f, rfl⟩
        · exact ⟨.inr f, rfl⟩
    apply h.trans
    apply Iff.trans _ eval_bexsLTSucc'.symm
    have e₁ (d : ℕ) : d ∈ Set.range (encode : L.Func k → ℕ) ↔ L.IsFunc k d := L.iff_isFunc
    have e₂ (d : ℕ) : d ∈ Set.range (encode : S.Func k → ℕ) ↔ S.IsFunc k d := S.iff_isFunc
    have e (d : ℕ) : d = c ∨ d < c ↔ d ≤ c := (Nat.le_iff_lt_or_eq.trans or_comm).symm
    apply exists_congr
    intro d
    apply and_congr (e d).symm
    simp [e₁, e₂]
    rfl
  rel_iff {k c} := by
    have h : c ∈ Set.range (encode : (L.add S).Rel k → ℕ) ↔
        ∃ d ≤ c, c = 2 * d ∧ d ∈ Set.range (encode : L.Rel k → ℕ) ∨
          c = 2 * d + 1 ∧ d ∈ Set.range (encode : S.Rel k → ℕ) := by
      constructor
      · rintro ⟨R | R, rfl⟩
        · exact ⟨encode R, Nat.le_mul_of_pos_left _ two_pos, .inl ⟨rfl, R, rfl⟩⟩
        · exact ⟨encode R, Nat.le_succ_of_le <| Nat.le_mul_of_pos_left _ two_pos,
            .inr ⟨rfl, R, rfl⟩⟩
      · rintro ⟨d, -, ⟨rfl, R, rfl⟩ | ⟨rfl, R, rfl⟩⟩
        · exact ⟨.inl R, rfl⟩
        · exact ⟨.inr R, rfl⟩
    apply h.trans
    apply Iff.trans _ eval_bexsLTSucc'.symm
    have e₁ (d : ℕ) : d ∈ Set.range (encode : L.Rel k → ℕ) ↔ L.IsRel k d := L.iff_isRel
    have e₂ (d : ℕ) : d ∈ Set.range (encode : S.Rel k → ℕ) ↔ S.IsRel k d := S.iff_isRel
    have e (d : ℕ) : d = c ∨ d < c ↔ d ≤ c := (Nat.le_iff_lt_or_eq.trans or_comm).symm
    apply exists_congr
    intro d
    apply and_congr (e d).symm
    simp [e₁, e₂]
    rfl

instance (k : ℕ) : (Language.predicate k).LORDefinable where
  func := .mkSigma “n f. ⊥”
  rel := .mkSigma “n r. n = ↑k ∧ r = 0”
  func_iff {n c} := by
    have h : c ∉ Set.range (encode : (Language.predicate k).Func n → ℕ) :=
      fun ⟨f, _⟩ ↦ f.elim
    simp [h]
  rel_iff {n c} := by
    have h : c ∈ Set.range (encode : (Language.predicate k).Rel n → ℕ) ↔ n = k ∧ c = 0 := by
      constructor
      · rintro ⟨⟨⟩, rfl⟩
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨.pred, rfl⟩
    rw [h]
    simp

end FFL.FirstOrder.Arithmetic.Bootstrapping
