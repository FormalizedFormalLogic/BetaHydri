module

public import BetaHydri.Propositional.Kripke.Basic
public import BetaHydri.ToMathlib.Order.WithLeaves

/-!
# Adding leaves to Kripke models
-/

@[expose] public section

namespace FFL.Propositional.Kripke.Model

open WithLeaves

variable {κ α : Type*} [Preorder κ] {M : Model κ α} {m : κ → κ} {hm : ∀ x, m x ≤ x} {x : κ}
  {a : α} {A : Formula α}

/-- `M` with a leaf below every world `x`, carrying the valuation of the later world `m x`. -/
def addLeaves (M : Model κ α) (m : κ → κ) (hm : ∀ x, m x ≤ x) : Model (WithLeaves κ) α where
  Val
    | world x => M.Val x
    | leaf x => M.Val (m x)
  val_persistent {x y a} hyx h := by
    cases x <;> cases y
    case world.world => exact M.val_persistent hyx h
    case world.leaf x y => exact M.val_persistent ((hm y).trans hyx) h
    case leaf.world => exact absurd hyx not_world_le_leaf
    case leaf.leaf => rwa [leaf_le_leaf.mp hyx]

@[simp, grind =]
lemma addLeaves_val_world : (M.addLeaves m hm).Val (world x) a ↔ M.Val x a := Iff.rfl

@[simp, grind =]
lemma addLeaves_val_leaf : (M.addLeaves m hm).Val (leaf x) a ↔ M.Val (m x) a := Iff.rfl

@[simp, grind =]
lemma forces_addLeaves_leaf (hmin : ∀ x, IsMin (m x)) :
    leaf x ⊩[M.addLeaves m hm] A ↔ m x ⊩[M] A := by
  induction A with
  | hatom a => rfl
  | hfalsum => rfl
  | hand A B ihA ihB => exact and_congr ihA ihB
  | hor A B ihA ihB => exact or_congr ihA ihB
  | himp A B ihA ihB =>
    rw [forces_imp_of_isMin (isMin_leaf x), forces_imp_of_isMin (hmin x), ihA, ihB]

@[simp, grind =]
lemma forces_addLeaves_world (hmin : ∀ x, IsMin (m x)) :
    world x ⊩[M.addLeaves m hm] A ↔ x ⊩[M] A := by
  induction A generalizing x with
  | hatom a => rfl
  | hfalsum => rfl
  | hand A B ihA ihB => exact and_congr ihA ihB
  | hor A B ihA ihB => exact or_congr ihA ihB
  | himp A B ihA ihB =>
    constructor
    · intro h y hyx hA
      exact ihB.mp <| h (world y) hyx (ihA.mpr hA)
    · intro h z hzx hA
      cases z with
      | world y => exact ihB.mpr <| h y hzx (ihA.mp hA)
      | leaf y =>
        apply (forces_addLeaves_leaf hmin).mpr
        exact h (m y) ((hm y).trans hzx) ((forces_addLeaves_leaf hmin).mp hA)

end FFL.Propositional.Kripke.Model

end
