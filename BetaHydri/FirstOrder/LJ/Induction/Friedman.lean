module

public import BetaHydri.FirstOrder.LJ.Friedman
public import BetaHydri.FirstOrder.LJ.Induction.Basic

@[expose] public section
/-!
# Friedman's translation of `LJI` derivations

- [Fri78]
- [TvD88, Ch. 3]
-/

namespace FFL.FirstOrder.Arithmetic

open Semiformulaᵢ

namespace LJI.Derivation

/-- If the Friedman translation of every axiom of the base theory is provable and the induction
class is closed under the translation, then the Friedman translation of a derivation in `𝓢` is a
derivation in `𝓢`, where an empty succedent becomes `A`. -/
axiom friedman {𝓢 : LJI}
    (hT : ∀ (A : Propositionᵢ ℒₒᵣ), ∀ σ ∈ 𝓢.theory,
      0 ⊢ᴵ[𝓢] some (friedman A (σ : Propositionᵢ ℒₒᵣ)))
    (hD : ∀ (A : Semipropositionᵢ ℒₒᵣ 1) φ, 𝓢.inductionClass φ → 𝓢.inductionClass (friedman A φ))
    (A : Propositionᵢ ℒₒᵣ) {Γ : LJ.Sequent ℒₒᵣ} {Ξ : LJ.Head ℒₒᵣ} :
    Γ ⊢ᴵ[𝓢] Ξ → Γ.map (friedman A) ⊢ᴵ[𝓢] some (Ξ.elim A (friedman A))

end LJI.Derivation

end FFL.FirstOrder.Arithmetic
