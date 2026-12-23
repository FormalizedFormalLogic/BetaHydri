module

public import BetaHydri.FirstOrder.Arithmetic.HA.Basic
public import BetaHydri.FirstOrder.Arithmetic.iPeanoMinus.NegativeTranslation
public import BetaHydri.FirstOrder.LJ.Induction.Friedman

@[expose] public section
/-!
# Friedman's translation for `𝗛𝗔`

- [Fri78]
- [TvD88, Ch. 3]
-/

namespace FFL.FirstOrder.Arithmetic

/-- If `𝗛𝗔` derives a sequent, then it derives the Friedman translation of the sequent, where an
empty succedent becomes `A`. -/
theorem HeytingArithmetic.derivable_friedman (A : Propositionᵢ ℒₒᵣ) {Γ : LJ.Sequent ℒₒᵣ}
    {Ξ : LJ.Head ℒₒᵣ} (h : Γ ⊢ᴵ[𝗛𝗔] Ξ) :
    Γ.map (Semiformulaᵢ.friedman A) ⊢ᴵ[𝗛𝗔] some (Ξ.elim A (Semiformulaᵢ.friedman A)) :=
  LJI.Derivable.friedman (fun A σ hσ ↦
    ⟨(LJI.Derivation.axm hσ).cutOne <| .ofLJ <|
      LJ.Derivation.friedmanOfHasCoherentAntecedents A _
        (by simpa using IntuitionisticPeanoMinus.hasCoherentAntecedents σ hσ)⟩)
    (fun _ _ _ ↦ trivial) h A

end FFL.FirstOrder.Arithmetic
