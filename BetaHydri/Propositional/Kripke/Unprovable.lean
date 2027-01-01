module

public import BetaHydri.Propositional.Kripke.Basic

/-!
# Formulas unprovable in intuitionistic propositional logic

A finite Kripke countermodel to the distribution of an implication with a negated antecedent over
disjunction.
-/

@[expose] public section

namespace FFL.Propositional.Logic.Int

open Kripke Kripke.Model Kripke.Model.World

variable {α : Type*} {a b c : α}

/-- A root below three worlds, at which only `a`, only `b` and only `c` hold. -/
private abbrev negImpOrModel (a b c : α) : Model (Fin 4) α where
  Rel' x y := x = 0 ∨ x = y
  Val' x v := x = 1 ∧ v = a ∨ x = 2 ∧ v = b ∨ x = 3 ∧ v = c
  rel_refl _ := .inr rfl
  rel_trans _ _ := by omega
  val_persistent h _ := by grind

lemma unprovable_neg_imp_or_distrib (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    𝐈𝐧𝐭 ⊬ (∼#a 🡒 #b ⋎ #c) 🡒 (∼#a 🡒 #b) ⋎ (∼#a 🡒 #c) := by
  by_contra h
  let K := negImpOrModel a b c
  have hrel : ∀ x y : Fin 4, K.Rel x y ↔ x = 0 ∨ x = y := fun _ _ ↦ Iff.rfl
  have hval : ∀ (x : Fin 4) (v : α), K x v ↔ x = 1 ∧ v = a ∨ x = 2 ∧ v = b ∨ x = 3 ∧ v = c :=
    fun _ _ ↦ Iff.rfl
  have hneg : ∀ x : Fin 4, x = 2 ∨ x = 3 → x ⊩[K] ∼#a := by
    intro x hx y Rxy hy
    obtain rfl : x = y := by
      rcases (hrel x y).mp Rxy with rfl | h
      · simp at hx
      · exact h
    rcases (hval x a).mp hy with ⟨rfl, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · simp at hx
    · exact hab h
    · exact hac h
  have h₁ : (0 : Fin 4) ⊩[K] ∼#a 🡒 #b ⋎ #c := by
    intro x _ hx
    have h₂ : ∀ x : Fin 4, x = 0 ∨ x = 1 → K.Rel x 1 := by
      intro x hx
      rw [hrel]
      omega
    have h₃ : ∀ x : Fin 4, ¬(x = 0 ∨ x = 1) → x = 2 ∨ x = 3 := by decide
    have h₄ : x = (2 : Fin 4) ∨ x = (3 : Fin 4) :=
      h₃ x fun h ↦ hx 1 (h₂ x h) <| (hval 1 a).mpr <| .inl ⟨rfl, rfl⟩
    rcases h₄ with rfl | rfl
    · exact .inl <| (hval 2 b).mpr <| .inr <| .inl ⟨rfl, rfl⟩
    · exact .inr <| (hval 3 c).mpr <| .inr <| .inr ⟨rfl, rfl⟩
  rcases kripke_sound K h (0 : Fin 4) (0 : Fin 4) (K.rel_refl _) h₁ with h₂ | h₂
  · have h₃ := (hval 3 b).mp <| h₂ (3 : Fin 4) (.inl rfl) (hneg 3 (.inr rfl))
    simp [hbc, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide] at h₃
  · have h₃ := (hval 2 c).mp <| h₂ (2 : Fin 4) (.inl rfl) (hneg 2 (.inl rfl))
    simp [hbc.symm, show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide] at h₃

end FFL.Propositional.Logic.Int

end
