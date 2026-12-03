import Qhl.Examples.HubbardLCUArray
import Qhl.HSpace.LCUCoherent

/-! Independent Hamiltonian data for the coherent LCU proof. -/
namespace Qhl.HubbardLCUCoherent
open Qhl Qhl.HubbardLCU Qhl.HubbardLCUArray Qhl.BravyiKitaev Finset
open scoped ComplexInnerProductSpace ComplexOrder
variable (x : ℕ) (hx : 0 < x)

/-- Each branch is a signed Hermitian Pauli involution, including zero weights. -/
noncomputable def signedTerm (σ : ST) (i : AncL x) : System x →ₗ[ℂ] System x :=
  ((sg x σ i : ℝ) : ℂ) • pauliString (str x i)

/-- The normalized Hamiltonian sum. The program's normalized fallback weights
make this mathematical operator total; the `H/λ` target still assumes `λ>0`. -/
noncomputable def normalizedHamiltonian (σ : ST) : System x →ₗ[ℂ] System x :=
  ∑ i : AncL x, ((am x hx σ i ^ 2 : ℝ) : ℂ) • signedTerm x σ i

theorem adjoint_signedTerm (σ : ST) (i : AncL x) :
    LinearMap.adjoint (signedTerm x σ i) = signedTerm x σ i := by
  simp only [signedTerm, map_smulₛₗ, Complex.conj_ofReal, adjoint_pauliString]

theorem signedTerm_comp_self (σ : ST) (i : AncL x) :
    signedTerm x σ i ∘ₗ signedTerm x σ i = 1 := by
  simp only [signedTerm, LinearMap.smul_comp, LinearMap.comp_smul,
    smul_smul, pauliString_comp_self]
  rw [← Complex.ofReal_mul, sg_sq, Complex.ofReal_one, one_smul]

theorem isUnitary_signedTerm (σ : ST) (i : AncL x) :
    IsUnitary (signedTerm x σ i) := by
  constructor <;> rw [adjoint_signedTerm, signedTerm_comp_self]

theorem adjoint_normalizedHamiltonian (σ : ST) :
    LinearMap.adjoint (normalizedHamiltonian x hx σ) = normalizedHamiltonian x hx σ := by
  simp only [normalizedHamiltonian, map_sum, map_smulₛₗ,
    Complex.conj_ofReal, adjoint_signedTerm]

theorem normalizedHamiltonian_apply (σ : ST) (w : System x) :
    normalizedHamiltonian x hx σ w = beVec x hx w σ := by
  simp only [normalizedHamiltonian, signedTerm, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_smul, beVec, Complex.ofReal_mul]

theorem normalizedHamiltonian_eq (σ : ST) (hLam : 0 < lam x σ) :
    normalizedHamiltonian x hx σ = (((lam x σ)⁻¹ : ℝ) : ℂ) • hubbardOp x σ.1 σ.2 := by
  refine LinearMap.ext fun w => ?_
  exact (normalizedHamiltonian_apply x hx σ w).trans (beVec_eq x hx w σ hLam)

/-- The complete SELECT profile uses only the independent signed terms. -/
noncomputable def coefficient (σ : ST) (A B : System x →ₗ[ℂ] System x)
    (i : AncL x) : System x →ₗ[ℂ] System x :=
  A + (signedTerm x σ i - normalizedHamiltonian x hx σ) ∘ₗ B

theorem select_coefficient (σ : ST) (A B : System x →ₗ[ℂ] System x) (i : AncL x) :
    signedTerm x σ i ∘ₗ coefficient x hx σ A B i =
      coefficient x hx σ
        (LCUCoherent.first (normalizedHamiltonian x hx σ) A B)
        (LCUCoherent.second (normalizedHamiltonian x hx σ) A B) i := by
  exact LCUCoherent.select_bridge (normalizedHamiltonian x hx σ) (signedTerm x σ i)
    A B (signedTerm_comp_self x σ i)

end Qhl.HubbardLCUCoherent
