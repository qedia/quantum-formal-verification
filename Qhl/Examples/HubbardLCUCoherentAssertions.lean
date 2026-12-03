import Qhl.Examples.HubbardLCUCoherentFacts
import Qhl.HSpace.CoherentEffect

/-! Closed array predicates for the coherent LCU source derivation. -/
namespace Qhl.HubbardLCUCoherent
open Qhl Qhl.HubbardLCU Qhl.HubbardLCUArray Finset
open scoped ComplexInnerProductSpace ComplexOrder NNReal
variable (x : ℕ) (hx : 0 < x) {R : Type*}

abbrev Parameters (R : Type*) := ST × R
abbrev Store (R : Type*) := STc × R
def parameters (σ : Store R) : Parameters R := (coef σ.1, σ.2)

/-- One common effect premise for all explicit LCU cuts. -/
def Admissible (A B : Parameters R → System x →ₗ[ℂ] System x) : Prop :=
  ∀ p, LinearMap.adjoint (A p) ∘ₗ A p + LinearMap.adjoint (B p) ∘ₗ
    (1-normalizedHamiltonian x hx p.1 ∘ₗ normalizedHamiltonian x hx p.1) ∘ₗ B p ≤ 1

noncomputable def effectAssertion (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
    (T : Parameters R → System x →ₗ[ℂ] World x)
    (hT : ∀ p, LinearMap.adjoint (T p) ∘ₗ T p ≤ 1)
    (δ : R → ℝ≥0) (complemented : Bool) : Assn (Store R) (QubitCells (WL x)) where
  op σ := coherentEffect K (T (parameters σ)) (δ σ.2) complemented
  isEffect σ := isEffect_coherentEffect hK _ (hT _) _ (δ σ.2).coe_nonneg complemented

noncomputable def coherentAssertion (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
    (A B : Parameters R → System x →ₗ[ℂ] System x) (hAB : Admissible x hx A B)
    (δ : R → ℝ≥0) (complemented : Bool) : Assn (Store R) (QubitCells (WL x)) :=
  effectAssertion x K hK (fun p => coherentMap x hx p.1 (A p) (B p))
    (fun p => by rw [coherent_gram]; exact hAB p) δ complemented

theorem admissible_updated (A B : Parameters R → System x →ₗ[ℂ] System x)
    (hAB : Admissible x hx A B) :
    Admissible x hx
      (fun p => LCUCoherent.first (normalizedHamiltonian x hx p.1) (A p) (B p))
      (fun p => LCUCoherent.second (normalizedHamiltonian x hx p.1) (A p) (B p)) := by
  intro p
  have h := LCUCoherent.gram_preserved (normalizedHamiltonian x hx p.1) (A p) (B p)
    (adjoint_normalizedHamiltonian x hx p.1)
  exact h.le.trans (hAB p)

theorem coherentAssertion_op (K : System x →ₗ[ℂ] System x) (hK : IsEffect K)
    (A B : Parameters R → System x →ₗ[ℂ] System x) (hAB : Admissible x hx A B)
    (δ : R → ℝ≥0) (complemented : Bool) (σ : Store R) :
    (coherentAssertion x hx K hK A B hAB δ complemented).op σ =
      coherentEffect K (coherentMap x hx (coef σ.1) (A (coef σ.1,σ.2))
        (B (coef σ.1,σ.2))) (δ σ.2) complemented := rfl

end Qhl.HubbardLCUCoherent
