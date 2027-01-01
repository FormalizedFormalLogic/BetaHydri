module

public import BetaHydri.IntuitionisticProvabilityLogic.Formula
public import Foundation.ProvabilityLogic.Formula

/-!
# Classical reading of intuitionistic modal formulas

`Aᶜ` reads an intuitionistic modal formula `A` as a classical one, and `Aⁱ` reads a classical
formula `A`, whose connectives are `⊥`, `🡒` and `□`, as an intuitionistic one.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

namespace Formula

variable {α : Type*} {A B : Formula α}

/-- The classical reading `Aᶜ` of an intuitionistic modal formula `A`, with each connective read
classically. -/
def toClassical : Formula α → ProvabilityLogic.Formula α
  | #a       => #a
  | ⊥        => ⊥
  | .and A B => A.toClassical ⋏ B.toClassical
  | .or A B  => A.toClassical ⋎ B.toClassical
  | .imp A B => A.toClassical 🡒 B.toClassical
  | .box A   => □A.toClassical

@[inherit_doc]
scoped[FFL.IntuitionisticProvabilityLogic] postfix:max "ᶜ" => Formula.toClassical

@[simp, grind =]
lemma toClassical_atom {a : α} : (#a)ᶜ = (#a : ProvabilityLogic.Formula α) := rfl

@[simp, grind =]
lemma toClassical_bot : (⊥ : Formula α)ᶜ = ⊥ := rfl

@[simp, grind =]
lemma toClassical_top : (⊤ : Formula α)ᶜ = ⊤ := rfl

@[simp, grind =]
lemma toClassical_and : (A ⋏ B)ᶜ = Aᶜ ⋏ Bᶜ := rfl

@[simp, grind =]
lemma toClassical_or : (A ⋎ B)ᶜ = Aᶜ ⋎ Bᶜ := rfl

@[simp, grind =]
lemma toClassical_imp : (A 🡒 B)ᶜ = Aᶜ 🡒 Bᶜ := rfl

@[simp, grind =]
lemma toClassical_neg : (∼A)ᶜ = ∼Aᶜ := rfl

@[simp, grind =]
lemma toClassical_box : (□A)ᶜ = □Aᶜ := rfl

end Formula

end FFL.IntuitionisticProvabilityLogic

namespace FFL.ProvabilityLogic.Formula

open scoped FFL.IntuitionisticProvabilityLogic

variable {α : Type*} {A B : Formula α}

/-- The intuitionistic reading `Aⁱ` of a classical modal formula `A`, which keeps the atoms, `⊥`,
`🡒` and `□`. -/
def toIntuitionistic : Formula α → IntuitionisticProvabilityLogic.Formula α
  | #a    => #a
  | ⊥     => ⊥
  | A 🡒 B => A.toIntuitionistic 🡒 B.toIntuitionistic
  | □A    => □A.toIntuitionistic

@[inherit_doc]
scoped[FFL.IntuitionisticProvabilityLogic] postfix:max "ⁱ" =>
  FFL.ProvabilityLogic.Formula.toIntuitionistic

@[simp, grind =]
lemma toIntuitionistic_atom {a : α} :
    (#a : Formula α)ⁱ = (#a : IntuitionisticProvabilityLogic.Formula α) :=
  rfl

@[simp, grind =]
lemma toIntuitionistic_bot : (⊥ : Formula α)ⁱ = ⊥ := rfl

@[simp, grind =]
lemma toIntuitionistic_top : (⊤ : Formula α)ⁱ = ⊤ := rfl

@[simp, grind =]
lemma toIntuitionistic_imp : (A 🡒 B)ⁱ = Aⁱ 🡒 Bⁱ := rfl

@[simp, grind =]
lemma toIntuitionistic_neg : (∼A)ⁱ = ∼Aⁱ := rfl

@[simp, grind =]
lemma toIntuitionistic_and : (A ⋏ B)ⁱ = ∼(Aⁱ 🡒 ∼Bⁱ) := rfl

@[simp, grind =]
lemma toIntuitionistic_or : (A ⋎ B)ⁱ = ∼Aⁱ 🡒 Bⁱ := rfl

@[simp, grind =]
lemma toIntuitionistic_box : (□A)ⁱ = □Aⁱ := rfl

@[simp, grind =]
lemma toClassical_toIntuitionistic : (Aⁱ)ᶜ = A := by
  induction A with
  | atom | falsum => rfl
  | imp A B ihA ihB => simp [ihA, ihB]
  | box A ih => simp [ih]

end FFL.ProvabilityLogic.Formula

end
