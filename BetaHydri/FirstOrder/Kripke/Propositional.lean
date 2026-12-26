module

public import BetaHydri.FirstOrder.Kripke.Basic
public import BetaHydri.FirstOrder.LJ.Propositional
public import BetaHydri.Propositional.Kripke.Basic

/-!
# Propositional Kripke models on the worlds of first-order Kripke models

If a propositional Kripke model on the worlds of a first-order one values each variable by the
forcing of a sentence, then the two agree on every interpreted formula.
-/

@[expose] public section

namespace FFL.FirstOrder.Kripke.Structure

open Propositional Propositional.Kripke Propositional.Kripke.Model
open scoped FFL.FirstOrder.KripkeStructure

variable {α : Type*} {L : Language} {K : Kripke.Structure L} {N : Propositional.Kripke.Model K α}
  {f : α → Sentenceᵢ L}

lemma forces_interpret_iff (h : ∀ a (w : K), w ⊩[![]|Empty.elim] f a ↔ N.Val w a)
    {A : Propositional.Formula α} {w : K} :
    w ⊩[![]|Empty.elim] A.interpret f ↔ w ⊩[N] A := by
  induction A generalizing w with
  | hatom a => exact h a w
  | hfalsum => exact iff_of_false Forces.falsum not_forces_bot
  | hand A B ihA ihB => exact and_congr ihA ihB
  | hor A B ihA ihB => exact or_congr ihA ihB
  | himp A B ihA ihB => exact forall₂_congr fun _ _ ↦ imp_congr ihA ihB

end FFL.FirstOrder.Kripke.Structure

end
