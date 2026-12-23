module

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

open Semiformulaᵢ

/-- `A` derives the Friedman translation `φ^A` of every proposition `φ`. -/
axiom friedmanIntro (A φ : Propositionᵢ L) : ⦃A⦄ ⊢ᴸᴶ¹ some (friedman A φ)

/-- The Friedman translation of a derivation, where an empty succedent becomes `A`. -/
axiom friedman (A : Propositionᵢ L) {Γ : LJ.Sequent L} {Ξ : LJ.Head L} :
    Γ ⊢ᴸᴶ¹ Ξ → Γ.map (friedman A) ⊢ᴸᴶ¹ some (Ξ.elim A (friedman A))

end LJ.Derivation

end FFL.FirstOrder
