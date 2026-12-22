module

public import BetaHydri.FirstOrder.Syntax.Intuitionistic.Eq
public import Foundation.FirstOrder.Arithmetic.Q.Basic

@[expose] public section
/-!
# Intuitionistic Robinson arithmetic $\mathsf{iQ}$

The axioms of Robinson's $\mathsf{Q}$ read over intuitionistic logic $\mathbf{LJ}$.
-/

namespace FFL.FirstOrder.Arithmetic

inductive IsIntuitionisticRobinsonQAxiom : Sentenceᵢ ℒₒᵣ → Prop
  | equal : ∀ σ ∈ 𝗘𝗤ᵢ ℒₒᵣ, IsIntuitionisticRobinsonQAxiom σ
  | succNeZero : IsIntuitionisticRobinsonQAxiom ᵢ“∀ a, a + 1 ≠ 0”
  | succInj : IsIntuitionisticRobinsonQAxiom ᵢ“∀ a b, a + 1 = b + 1 → a = b”
  | zeroOrSucc : IsIntuitionisticRobinsonQAxiom ᵢ“∀ a, a = 0 ∨ ∃ b, a = b + 1”
  | addZero : IsIntuitionisticRobinsonQAxiom ᵢ“∀ a, a + 0 = a”
  | addSucc : IsIntuitionisticRobinsonQAxiom ᵢ“∀ a b, a + (b + 1) = (a + b) + 1”
  | mulZero : IsIntuitionisticRobinsonQAxiom ᵢ“∀ a, a * 0 = 0”
  | mulSucc : IsIntuitionisticRobinsonQAxiom ᵢ“∀ a b, a * (b + 1) = a * b + a”
  | ltDef : IsIntuitionisticRobinsonQAxiom ᵢ“∀ a b, a < b ↔ ∃ c, c + (a + 1) = b”

def IntuitionisticRobinsonQ : Theoryᵢ ℒₒᵣ := {σ | IsIntuitionisticRobinsonQAxiom σ}

notation "𝗶𝗤" => IntuitionisticRobinsonQ

end FFL.FirstOrder.Arithmetic
