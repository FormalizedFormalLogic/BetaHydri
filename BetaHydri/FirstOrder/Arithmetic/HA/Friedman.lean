module

public import BetaHydri.FirstOrder.Arithmetic.HA.Basic
public import BetaHydri.FirstOrder.LJ.Induction.Friedman

@[expose] public section
/-!
# Friedman's translation for `𝗛𝗔`

- [Fri78]
- [TvD88, Ch. 3]
-/

namespace FFL.FirstOrder.Arithmetic

open Semiformulaᵢ

/-- If `𝗛𝗔` derives a sequent, then it derives the Friedman translation of the sequent, where an
empty succedent becomes `A`. -/
axiom HeytingArithmetic.derivable_friedman (A : Propositionᵢ ℒₒᵣ) {Γ : LJ.Sequent ℒₒᵣ}
    {Ξ : LJ.Head ℒₒᵣ} : Γ ⊢ᴵ[𝗛𝗔] Ξ → Γ.map (friedman A) ⊢ᴵ[𝗛𝗔] some (Ξ.elim A (friedman A))

end FFL.FirstOrder.Arithmetic
