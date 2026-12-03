import Qhl.Examples.HubbardLCUCoherentAssertions
import Qhl.HSpace.CoherentCompression

/-! Mathematical target specialization of the coherent LCU predicates. -/
namespace Qhl.HubbardLCUCoherent
open Qhl HubbardLCU HubbardLCUArray Finset
open scoped ComplexOrder NNReal
variable (x : ℕ) (hx : 0 < x) {R : Type*}

theorem coherent_compression (σ : ST) (A B : System x →ₗ[ℂ] System x) :
    LinearMap.adjoint (vacuumMap x) ∘ₗ coherentMap x hx σ A B = A := by
  rw [coherentMap, LinearMap.comp_add, ← LinearMap.comp_assoc,
    ← LinearMap.comp_assoc, vacuum_isometry, vacuum_adjoint_failure]
  simp only [Module.End.one_eq_id, LinearMap.id_comp, LinearMap.zero_comp, add_zero]

theorem block_admissible : Admissible x hx
    (fun p : Parameters R => normalizedHamiltonian x hx p.1) (fun _ => 1) := by
  intro p
  rw [adjoint_normalizedHamiltonian, LinearMap.adjoint_one]
  simp only [Module.End.one_eq_id, LinearMap.id_comp, LinearMap.comp_id]
  apply le_of_eq
  abel

end Qhl.HubbardLCUCoherent
