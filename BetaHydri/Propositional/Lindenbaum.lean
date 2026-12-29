module

public import BetaHydri.FirstOrder.Syntax.Intuitionistic.Coding
public import BetaHydri.Propositional.Interpret
public import Foundation.Propositional.Heyting.Semantics
public import Mathlib.Order.Heyting.Hom

/-!
# The Lindenbaum algebra of intuitionistic propositional logic

The Lindenbaum algebra of intuitionistic propositional logic is the free Heyting algebra on the
classes of the propositional variables. A realization induces a Heyting homomorphism from it to the
Lindenbaum algebra of an intuitionistic theory.
-/

@[expose] public section

namespace FFL.Propositional

open FirstOrder FFL.Entailment

variable {α H : Type*} {L : Language}

namespace Logic.Int

lemma hVal_eq_top_of_provable [HeytingAlgebra H] {A : Formula α}
    (h : (𝐈𝐧𝐭 : Logic α) ⊢ A) (g : α → H) : A.hVal g = ⊤ := by
  nontriviality H
  apply Heyting.Model.mod_models_iff.mp (Heyting.Model.sound h) ⟨H, g⟩
  constructor
  rintro _ ⟨B, rfl⟩
  simp [Heyting.Model.val_def, Axioms.EFQ]

/-- The extension of an assignment of elements of a Heyting algebra to the propositional variables
to a Heyting homomorphism on the Lindenbaum algebra. -/
def lift [DecidableEq α] [HeytingAlgebra H] (g : α → H) :
    HeytingHom (LindenbaumAlgebra (𝐈𝐧𝐭 : Logic α)) H where
  toFun := Quotient.lift (Formula.hVal g) fun A B h ↦ by
    have h₁ : (A 🡘 B).hVal g = ⊤ := hVal_eq_top_of_provable h g
    simp only [LogicalConnective.iff, Formula.hVal_and, Formula.hVal_imp, inf_eq_top_iff,
      himp_eq_top_iff] at h₁
    exact le_antisymm h₁.1 h₁.2
  map_sup' x y := by
    induction x, y using Quotient.inductionOn₂
    rfl
  map_inf' x y := by
    induction x, y using Quotient.inductionOn₂
    rfl
  map_bot' := rfl
  map_himp' x y := by
    induction x, y using Quotient.inductionOn₂
    rfl

@[simp]
lemma lift_mk [DecidableEq α] [HeytingAlgebra H] (g : α → H) (A : Formula α) :
    lift g ⟦A⟧ = A.hVal g := rfl

@[ext]
lemma heytingHom_ext [DecidableEq α] [HeytingAlgebra H]
    {h₁ h₂ : HeytingHom (LindenbaumAlgebra (𝐈𝐧𝐭 : Logic α)) H}
    (h : ∀ a, h₁ ⟦#a⟧ = h₂ ⟦#a⟧) : h₁ = h₂ := by
  apply DFunLike.ext
  intro x
  induction x using Quotient.ind with
  | _ A =>
    induction A with
    | atom a => exact h a
    | falsum => exact (map_bot h₁).trans (map_bot h₂).symm
    | and A B ihA ihB =>
      change h₁ (⟦A⟧ ⊓ ⟦B⟧) = h₂ (⟦A⟧ ⊓ ⟦B⟧)
      rw [map_inf, map_inf, ihA, ihB]
    | or A B ihA ihB =>
      change h₁ (⟦A⟧ ⊔ ⟦B⟧) = h₂ (⟦A⟧ ⊔ ⟦B⟧)
      rw [map_sup, map_sup, ihA, ihB]
    | imp A B ihA ihB =>
      change h₁ (⟦A⟧ ⇨ ⟦B⟧) = h₂ (⟦A⟧ ⇨ ⟦B⟧)
      rw [map_himp, map_himp, ihA, ihB]

lemma mk_atom_injective :
    Function.Injective fun a : α ↦
      (⟦#a⟧ : LindenbaumAlgebra (𝐈𝐧𝐭 : Logic α)) := by
  classical
  intro a b h
  simpa using congrArg (lift (a = ·)) h

lemma countable_of_injective_lindenbaumAlgebra [∀ k, Countable (L.Func k)]
    [∀ k, Countable (L.Rel k)] {T : Theoryᵢ L}
    {h : LindenbaumAlgebra (𝐈𝐧𝐭 : Logic α) → LindenbaumAlgebra T}
    (hh : Function.Injective h) : Countable α :=
  (hh.comp mk_atom_injective).countable

end Logic.Int

namespace Realization

variable [DecidableEq α] [DecidableEq (Sentenceᵢ L)] (T : Theoryᵢ L) (f : Realization α L)

/-- The Heyting homomorphism between Lindenbaum algebras induced by a realization. -/
def lindenbaumHom :
    HeytingHom (LindenbaumAlgebra (𝐈𝐧𝐭 : Logic α)) (LindenbaumAlgebra T) :=
  Logic.Int.lift fun a ↦ ⟦f.val a⟧

@[simp]
lemma lindenbaumHom_mk (A : Formula α) : f.lindenbaumHom T ⟦A⟧ = ⟦A.interpret f⟧ := by
  change A.hVal _ = _
  induction A with
  | atom => rfl
  | falsum => rfl
  | and _ _ ih₁ ih₂ =>
    rw [Formula.hVal_and, ih₁, ih₂]
    rfl
  | or _ _ ih₁ ih₂ =>
    rw [Formula.hVal_or, ih₁, ih₂]
    rfl
  | imp _ _ ih₁ ih₂ =>
    rw [Formula.hVal_imp, ih₁, ih₂]
    rfl

theorem lindenbaumHom_injective_iff :
    Function.Injective (f.lindenbaumHom T) ↔
      ∀ A : Formula α, T ⊢ A.interpret f ↔ (𝐈𝐧𝐭 : Logic α) ⊢ A := by
  constructor
  · intro h A
    constructor
    · intro hA
      apply LindenbaumAlgebra.provable_iff_eq_top.mpr
      apply h
      rw [lindenbaumHom_mk, map_top]
      exact LindenbaumAlgebra.provable_iff_eq_top.mp hA
    · exact Logic.Int.provable_interpret
  · intro h x y e
    induction x, y using Quotient.inductionOn₂ with
    | _ A B =>
      rw [lindenbaumHom_mk, lindenbaumHom_mk, LindenbaumAlgebra.of_eq_of] at e
      exact (LindenbaumAlgebra.of_eq_of _).mpr <| (h (A 🡘 B)).mp e

end Realization

end FFL.Propositional

end
