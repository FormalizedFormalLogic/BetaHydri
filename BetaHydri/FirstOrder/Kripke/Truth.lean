module

public import BetaHydri.FirstOrder.Kripke.Basic
public import BetaHydri.FirstOrder.Syntax.Classical.ToIntuitionistic

@[expose] public section
/-!
# The classical structure on the domain of a world

Each world `w` of a Kripke model carries a classical structure on its domain `𝓚.Domain w`. A
classical formula `φ` is true there if `w` forces its intuitionistic reading `φⁱ`.
-/

namespace FFL.FirstOrder.Kripke.Structure

open scoped FFL.FirstOrder.KripkeStructure

variable {L : Language} {𝓚 : Kripke.Structure L} {ξ : Type*} {n : ℕ}

instance (w : 𝓚) : Nonempty (𝓚.Domain w) := (𝓚.domain_nonempty w).to_subtype

/-- The classical structure of the world `w` on its domain. -/
@[instance_reducible]
def domainStructure (w : 𝓚) : Tarski.Structure L (𝓚.Domain w) where
  func _ f x := ⟨(𝓚.str w).func f fun i ↦ x i, 𝓚.func_mem w f fun i ↦ (x i).property⟩
  rel _ R x := (𝓚.str w).rel R fun i ↦ x i

variable {w : 𝓚} {bv : Fin n → 𝓚.Domain w} {fv : ξ → 𝓚.Domain w}

@[simp, grind =]
lemma coe_domainStructure_func {k} (f : L.Func k) (x : Fin k → 𝓚.Domain w) :
    ((𝓚.domainStructure w).func f x : 𝓚.Carrier) = (𝓚.str w).func f fun i ↦ x i := rfl

@[simp, grind =]
lemma domainStructure_rel {k} (R : L.Rel k) (x : Fin k → 𝓚.Domain w) :
    (𝓚.domainStructure w).rel R x ↔ (𝓚.str w).rel R fun i ↦ x i := Iff.rfl

@[simp, grind =]
lemma coe_val_domainStructure (t : Semiterm L ξ n) :
    ((t.val (s := 𝓚.domainStructure w) bv fv : 𝓚.Domain w) : 𝓚.Carrier) =
      𝓚.val w (fun i ↦ bv i) (fun x ↦ fv x) t := by
  induction t with
  | bvar x => rfl
  | fvar x => rfl
  | func f u ih => exact congrArg ((𝓚.str w).func f) (funext ih)

/-- If the world `w` forces the intuitionistic reading `φⁱ`, then `φ` is true in the classical
structure on the domain of `w`. -/
theorem Forces.eval_of_toIntuitionistic {φ : Semiformula L ξ n}
    (h : w ⊩[fun i ↦ bv i|fun x ↦ fv x] φⁱ) : φ.Eval (s := 𝓚.domainStructure w) bv fv := by
  have hcons : ∀ {m} (x : 𝓚.Domain w) (b : Fin m → 𝓚.Domain w),
      (fun i ↦ ((x :> b) i : 𝓚.Carrier)) = (x : 𝓚.Carrier) :> fun i ↦ (b i : 𝓚.Carrier) :=
    fun _ _ ↦ funext <| Fin.cases rfl fun _ ↦ rfl
  induction φ using Semiformula.rec' with
  | hverum => trivial
  | hfalsum => exact (Forces.falsum h).elim
  | hrel R t => simpa [Semiformula.eval_rel', Forces.rel] using h
  | hnrel R t =>
    simpa [Semiformula.eval_nrel', Forces.rel] using Forces.not.mp h w le_rfl
  | hand φ ψ ihφ ihψ => simpa using ⟨ihφ h.1, ihψ h.2⟩
  | hor φ ψ ihφ ihψ => simpa using h.imp ihφ ihψ
  | hall φ ih =>
    rw [Semiformula.eval_all]
    intro x
    apply ih
    rw [hcons]
    exact h w le_rfl x x.property
  | hexs φ ih =>
    obtain ⟨x, hx, h⟩ := h
    rw [Semiformula.eval_ex]
    use ⟨x, hx⟩
    apply ih
    rwa [hcons]

/-- If the intuitionistic reading of `σ` holds in a Kripke model, then `σ` is true in the classical
structure on the domain of every world. -/
lemma domainStructure_models_of_models_toIntuitionistic {σ : Sentence L} (h : 𝓚 ⊧ σⁱ) (w : 𝓚) :
    (𝓚.domainStructure w).toStruc ⊧ σ := by
  apply Forces.eval_of_toIntuitionistic
  rw [Matrix.empty_eq fun i : Fin 0 ↦ ((![] : Fin 0 → 𝓚.Domain w) i : 𝓚.Carrier),
    Subsingleton.elim (fun x : Empty ↦ ((x.elim : 𝓚.Domain w) : 𝓚.Carrier)) Empty.elim]
  exact h w

end FFL.FirstOrder.Kripke.Structure
