import Qhl.Register.WalkChebyshev
import Qhl.Examples.HubbardHamiltonianSpectral
import Qhl.Examples.HubbardLCUCoherentFacts

/-! Independent Chebyshev coefficients of the normalized Hubbard Hamiltonian.
Only the shared spectral calculus is reused; no QSP invariant or program
theorem is used in the walk proof. -/
namespace Qhl.HubbardWalk

open Qhl HubbardLCU HubbardLCUArray HubbardLCUCoherent Qubitization
open Qhl.HubbardQSPPolynomialData (eigenbasis signal coefficientSignal_eq)

variable (x : ℕ) (hx : 0 < x)

noncomputable def firstCoefficient (σ : ST) (r : ℕ) : System x →ₗ[ℂ] System x :=
  coefficientOperator (eigenbasis x hx σ)
    (fun i => (WalkChebyshev.first r (signal x hx σ i) : ℂ))

noncomputable def secondCoefficient (σ : ST) (r : ℕ) : System x →ₗ[ℂ] System x :=
  coefficientOperator (eigenbasis x hx σ)
    (fun i => (WalkChebyshev.second r (signal x hx σ i) : ℂ))

theorem first_adjoint (σ : ST) (r : ℕ) :
    LinearMap.adjoint (firstCoefficient x hx σ r) = firstCoefficient x hx σ r := by
  simp only [firstCoefficient, coefficientOperator_adjoint, Complex.conj_ofReal]

theorem coefficient_gram (σ : ST) (r : ℕ) :
    LinearMap.adjoint (firstCoefficient x hx σ r) ∘ₗ firstCoefficient x hx σ r +
      LinearMap.adjoint (secondCoefficient x hx σ r) ∘ₗ
        (1 - normalizedHamiltonian x hx σ ∘ₗ normalizedHamiltonian x hx σ) ∘ₗ
        secondCoefficient x hx σ r = 1 := by
  rw [← coefficientSignal_eq x hx σ]
  apply (eigenbasis x hx σ).toBasis.ext
  intro i
  rw [(eigenbasis x hx σ).coe_toBasis]
  simp only [firstCoefficient, secondCoefficient, LinearMap.add_apply,
    LinearMap.comp_apply, coefficientOperator_adjoint, coefficientOperator_apply,
    map_smul, LinearMap.sub_apply, Module.End.one_apply, coefficientSignal,
    map_sub, smul_smul, Complex.conj_ofReal]
  have hn : (WalkChebyshev.first r (signal x hx σ i) : ℂ)^2 +
      (1-(signal x hx σ i : ℂ)^2) *
        (WalkChebyshev.second r (signal x hx σ i) : ℂ)^2 = 1 := by
    exact_mod_cast WalkChebyshev.normalization r (signal x hx σ i)
  calc
    _ = ((WalkChebyshev.first r (signal x hx σ i) : ℂ)^2 +
      (1-(signal x hx σ i : ℂ)^2) *
        (WalkChebyshev.second r (signal x hx σ i) : ℂ)^2) • eigenbasis x hx σ i := by
      module
    _ = _ := by rw [hn, one_smul]

theorem coefficient_step (σ : ST) (r : ℕ) :
    firstCoefficient x hx σ r = LCUCoherent.first (normalizedHamiltonian x hx σ)
      (firstCoefficient x hx σ (r+1)) (secondCoefficient x hx σ (r+1)) ∧
    secondCoefficient x hx σ r = -LCUCoherent.second (normalizedHamiltonian x hx σ)
      (firstCoefficient x hx σ (r+1)) (secondCoefficient x hx σ (r+1)) := by
  rw [← coefficientSignal_eq x hx σ]
  constructor <;> apply (eigenbasis x hx σ).toBasis.ext <;> intro i <;>
    rw [(eigenbasis x hx σ).coe_toBasis]
  · simp only [firstCoefficient, secondCoefficient, LCUCoherent.first,
      Module.End.mul_eq_comp, coefficientSignal, coefficientOperator_apply, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply, map_smul,
      smul_smul]
    have h : (signal x hx σ i : ℂ) * WalkChebyshev.first (r+1) (signal x hx σ i) +
        (1-(signal x hx σ i : ℂ)^2) * WalkChebyshev.second (r+1) (signal x hx σ i) =
        WalkChebyshev.first r (signal x hx σ i) := by
      exact_mod_cast (WalkChebyshev.backward r (signal x hx σ i)).1
    rw [← h]
    module
  · simp only [firstCoefficient, secondCoefficient, LCUCoherent.second,
      Module.End.mul_eq_comp, coefficientSignal, coefficientOperator_apply, LinearMap.neg_apply,
      LinearMap.comp_apply, LinearMap.sub_apply, map_smul, smul_smul]
    have h : (WalkChebyshev.first (r+1) (signal x hx σ i) : ℂ) -
        (signal x hx σ i : ℂ) * WalkChebyshev.second (r+1) (signal x hx σ i) =
        -WalkChebyshev.second r (signal x hx σ i) := by
      exact_mod_cast (WalkChebyshev.backward r (signal x hx σ i)).2
    have h' : (WalkChebyshev.second r (signal x hx σ i) : ℂ) =
        -(WalkChebyshev.first (r+1) (signal x hx σ i) -
          (signal x hx σ i : ℂ) * WalkChebyshev.second (r+1) (signal x hx σ i)) := by
      rw [h, neg_neg]
    rw [h']
    module

@[simp] theorem first_zero (σ : ST) : firstCoefficient x hx σ 0 = 1 := by
  apply (eigenbasis x hx σ).toBasis.ext
  intro i
  rw [(eigenbasis x hx σ).coe_toBasis]
  simp [firstCoefficient, coefficientOperator_apply]

@[simp] theorem second_zero (σ : ST) : secondCoefficient x hx σ 0 = 0 := by
  apply (eigenbasis x hx σ).toBasis.ext
  intro i
  rw [(eigenbasis x hx σ).coe_toBasis]
  simp [secondCoefficient, coefficientOperator_apply]

theorem map_compression (σ : ST) (r : ℕ) :
    LinearMap.adjoint (vacuumMap x) ∘ₗ coherentMap x hx σ
      (firstCoefficient x hx σ r) (secondCoefficient x hx σ r) =
      firstCoefficient x hx σ r := by
  simp only [coherentMap, LinearMap.comp_add, ← LinearMap.comp_assoc,
    vacuum_isometry, vacuum_adjoint_failure, LinearMap.zero_comp,
    add_zero, Module.End.one_eq_id, LinearMap.id_comp]

@[simp] theorem final_map (σ : ST) :
    coherentMap x hx σ (firstCoefficient x hx σ 0) (secondCoefficient x hx σ 0) =
      vacuumMap x := by
  simp [coherentMap, Module.End.one_eq_id]

end Qhl.HubbardWalk
