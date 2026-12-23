module

public import BetaHydri.FirstOrder.Arithmetic.iPeanoMinus.Basic
public import BetaHydri.FirstOrder.Syntax.Classical.ToIntuitionistic
public import Foundation.FirstOrder.LJ.Basic

@[expose] public section
/-!
# Open formulas in `𝗶𝗣𝗔⁻`

Equality and order are decidable in `𝗶𝗣𝗔⁻`, and `𝗶𝗣𝗔⁻` proves the intuitionistic reading of
every open formula whose universal closure `𝗣𝗔⁻` proves.
-/

namespace FFL.FirstOrder.Arithmetic.IntuitionisticPeanoMinus

/-- Equality is decidable in `𝗶𝗣𝗔⁻`. -/
axiom provable_eq_or_not_eq : 𝗶𝗣𝗔⁻ ⊢ ᵢ“∀ x y, x = y ∨ ¬x = y”

/-- The order is decidable in `𝗶𝗣𝗔⁻`. -/
axiom provable_lt_or_not_lt : 𝗶𝗣𝗔⁻ ⊢ ᵢ“∀ x y, x < y ∨ ¬x < y”

/-- If `𝗣𝗔⁻` proves the universal closure of an open formula, then `𝗶𝗣𝗔⁻` proves the universal
closure of its intuitionistic reading. -/
axiom provable_toIntuitionistic_of_open {k : ℕ} {φ : ArithmeticSemisentence k} (hφ : φ.Open)
    (h : 𝗣𝗔⁻ ⊢ ∀¹* φ) : 𝗶𝗣𝗔⁻ ⊢ ∀¹* φⁱ

end FFL.FirstOrder.Arithmetic.IntuitionisticPeanoMinus
