module

public import BetaHydri.FirstOrder.Arithmetic.HA.Basic
public import BetaHydri.FirstOrder.Syntax.Classical.ToIntuitionistic
public import BetaHydri.FirstOrder.Syntax.Intuitionistic.Friedman
public import Foundation.FirstOrder.Arithmetic.Basic.Hierarchy
public import Foundation.FirstOrder.LJ.GoedelGentzen

@[expose] public section
/-!
# Translations of `Σ₁` formulas in `𝗛𝗔`

`𝗛𝗔` moves a double negation relativized to `A` out of a bounded universal quantifier, and derives
`(φⁱ 🡒 A) 🡒 A` from the Friedman translation of the negative translation of a `Σ₁` formula `φ`.
-/

namespace FFL.FirstOrder.Arithmetic

open Rewriting

/-- `𝗛𝗔` derives the double negation relativized to `A` of `∀ x < t, φ x` from
`∀ x < t, (φ x 🡒 A) 🡒 A`. -/
axiom HeytingArithmetic.derivable_ball_dn (φ : Semipropositionᵢ ℒₒᵣ 1) (A : Propositionᵢ ℒₒᵣ)
    (t : SyntacticTerm ℒₒᵣ) :
    ⦃∀¹ (ᵢ“x. x < !!(Rew.bShift t)” 🡒 (φ 🡒 Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A)⦄ ⊢ᴵ[𝗛𝗔]
      some (((∀¹ (ᵢ“x. x < !!(Rew.bShift t)” 🡒 φ)) 🡒 A) 🡒 A)

/-- For a `Σ₁` formula `φ`, `𝗛𝗔` derives `(φⁱ 🡒 A) 🡒 A` from the Friedman translation of the
negative translation of `φ`.

- [Fri78]
- [TvD88] -/
axiom HeytingArithmetic.derivable_dn_of_friedman {φ : ArithmeticProposition}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) (A : Propositionᵢ ℒₒᵣ) :
    ⦃φᴺ^[A]⦄ ⊢ᴵ[𝗛𝗔] some ((φⁱ 🡒 A) 🡒 A)

end FFL.FirstOrder.Arithmetic
