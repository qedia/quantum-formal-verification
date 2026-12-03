import Qhl.Examples.BKTransformData
import Qhl.Examples.BKTransformWp
import Qhl.Register.BravyiKitaevIntervals
import Qhl.Gate.Permutation
import Qhl.Logic.Source.CountedFamily
import Qhl.Logic.SysLiftRegister

/-! Closed parity-permutation operators for the original BK program. -/
namespace Qhl.BKTransform
open Finset BravyiKitaev

noncomputable def intervalUnitary (x : ℕ) (length : Fin (2 ^ x) → ℕ)
    (hpos : ∀ i, 0 < length i) : UnitaryOp (HS (QubitD (2 ^ x)) univ) :=
  permOp ((basisBitsEquiv x).trans
    ((intervalEquiv length hpos).trans (basisBitsEquiv x).symm))

theorem intervalUnitary_basis (x : ℕ) (length : Fin (2 ^ x) → ℕ)
    (hpos : ∀ i, 0 < length i) (f : Fin (2 ^ x) → Bool) :
    (intervalUnitary x length hpos : EndM (QubitD (2 ^ x)) univ) (ψIn x f) =
      ψIn x (intervalBits length f) := by
  change (intervalUnitary x length hpos : EndM (QubitD (2 ^ x)) univ)
    (prodV (QubitD (2 ^ x)) (fun i => qbit (f i))) =
    prodV (QubitD (2 ^ x)) (fun i => qbit (intervalBits length f i))
  rw [prodV_qbit_eq_deltav, prodV_qbit_eq_deltav]
  exact permOp_single _ _ _

/-- The permutation of the closed dyadic interval parities. -/
noncomputable def parityAt (x ell : ℕ) : UnitaryOp (HS (QubitD (2 ^ x)) univ) :=
  intervalUnitary x (fun i => dyadicLength ell i) (fun i => dyadicLength_pos ell i)

/-- The permutation of the closed partial-block parity profile. -/
noncomputable def parityMid (x ell k : ℕ) : UnitaryOp (HS (QubitD (2 ^ x)) univ) :=
  intervalUnitary x (fun i => innerLength ell k i) (fun i => innerLength_pos ell k i)

theorem parityAt_basis (x ell : ℕ) (f : Fin (2 ^ x) → Bool) :
    (parityAt x ell : EndM (QubitD (2 ^ x)) univ) (ψIn x f) =
      ψIn x (dyadicBits x ell f) := intervalUnitary_basis x _ _ f

theorem parityMid_basis (x ell k : ℕ) (f : Fin (2 ^ x) → Bool) :
    (parityMid x ell k : EndM (QubitD (2 ^ x)) univ) (ψIn x f) =
      ψIn x (innerBits x ell k f) := intervalUnitary_basis x _ _ f

theorem basis_op_ext (x : ℕ) {A B : EndM (QubitD (2 ^ x)) univ}
    (h : ∀ f : Fin (2 ^ x) → Bool, A (ψIn x f) = B (ψIn x f)) : A = B := by
  apply linM_ext (QubitD (2 ^ x))
  intro f
  have hf := h (fun i => f ⟨i, mem_univ i⟩)
  simpa only [ψIn, prodV_qbit_eq_deltav] using hf

theorem parityAt_zero (x : ℕ) : (parityAt x 0 : EndM (QubitD (2 ^ x)) univ) = 1 := by
  apply basis_op_ext x
  intro f
  rw [parityAt_basis, dyadicBits_zero, Module.End.one_apply]

theorem parityAt_top (x : ℕ) :
    (parityAt x x : EndM (QubitD (2 ^ x)) univ) = bkUnitary x := by
  apply basis_op_ext x
  intro f
  rw [parityAt_basis, dyadicBits_top, bkUnitary_basis]
  rfl

theorem parityMid_zero (x ell : ℕ) :
    (parityMid x ell 0 : EndM (QubitD (2 ^ x)) univ) = parityAt x ell := by
  apply basis_op_ext x
  intro f
  rw [parityMid_basis, innerBits_zero, parityAt_basis]

theorem parityMid_top (x ell : ℕ) :
    (parityMid x ell (2 ^ x) : EndM (QubitD (2 ^ x)) univ) = parityAt x (ell + 1) := by
  apply basis_op_ext x
  intro f
  rw [parityMid_basis, innerBits_top, parityAt_basis]

theorem gate_basis {x ell k : ℕ} (hlive : liveG x ell k) (f : Fin (2 ^ x) → Bool) :
    regLift ⟨regE x (ell, k), distE_of_live x hlive⟩ (gateE x (ell, k)) (ψIn x f) =
      ψIn x (cnotBit (cellC x ell k) (cellT x ell k) f) := by
  rw [regLift_regE_of_live x hlive]
  have h := regLift_pairGate_prodV (cellC x ell k) (cellT x ell k)
    (cellC_ne_cellT_of_live hlive) CNOT (fun i => qbit (f i))
    (CNOT_vpair (f (cellC x ell k)) (f (cellT x ell k)))
  refine h.trans ?_
  apply prodV_congr
  intro i _
  by_cases hit : i = cellT x ell k
  · subst i
    rw [Function.update_self, cnotBit, Function.update_self]
  · rw [Function.update_of_ne hit, cnotBit, Function.update_of_ne hit]
    by_cases hic : i = cellC x ell k
    · subst i
      rw [Function.update_self]
    · rw [Function.update_of_ne hic]

/-- A single local CNOT advances the independent parity permutation. -/
theorem parityMid_live {x ell k : ℕ} (hlive : liveG x ell k) :
    regLift ⟨regE x (ell, k), distE_of_live x hlive⟩ (gateE x (ell, k)) ∘ₗ
      (parityMid x ell k : EndM (QubitD (2 ^ x)) univ) = parityMid x ell (k + 1) := by
  apply basis_op_ext x
  intro f
  rw [LinearMap.comp_apply, parityMid_basis, gate_basis hlive, parityMid_basis,
    innerBits_succ_live hlive]

theorem parityMid_dead {x ell k : ℕ} (hdead : ¬liveG x ell k) :
    (parityMid x ell (k + 1) : EndM (QubitD (2 ^ x)) univ) = parityMid x ell k := by
  apply basis_op_ext x
  intro f
  rw [parityMid_basis, parityMid_basis, innerBits_succ_dead hdead]

end Qhl.BKTransform

namespace Qhl.BKTransformIntervals
open Finset BravyiKitaev BKTransform
open scoped ComplexOrder

variable {R S : Type*} [Fintype R] [DecidableEq R]
variable (x : ℕ)

private theorem sysLift_unitary (U : UnitaryOp (HS (QubitD (2 ^ x)) univ)) :
    IsUnitary (sysLift (L₂ := R) (U : EndM (QubitD (2 ^ x)) univ)) := by
  constructor
  · rw [adjoint_sysLift, ← sysLift_comp, U.isUnitary.1, sysLift_one]
  · rw [adjoint_sysLift, ← sysLift_comp, U.isUnitary.2, sysLift_one]

noncomputable def beta : UnitaryOp (HS (QubitCells (Fin (2 ^ x) ⊕ R)) univ) :=
  ⟨sysLift (bkUnitary x : EndM (QubitD (2 ^ x)) univ), sysLift_unitary x _⟩

noncomputable def outerUnitary (ell : ℕ) : UnitaryOp (HS (QubitCells (Fin (2 ^ x) ⊕ R)) univ) :=
  ⟨sysLift (parityAt x ell : EndM (QubitD (2 ^ x)) univ), sysLift_unitary x _⟩

noncomputable def mid (ell k : ℕ) : UnitaryOp (HS (QubitCells (Fin (2 ^ x) ⊕ R)) univ) :=
  ⟨sysLift (parityMid x ell k : EndM (QubitD (2 ^ x)) univ), sysLift_unitary x _⟩

variable (A : Assn S (QubitCells (Fin (2 ^ x) ⊕ R)))

private theorem conjugated_effect
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (U : UnitaryOp E) (T : E →ₗ[ℂ] E) (hT : IsEffect T) :
    IsEffect (LinearMap.adjoint U.val ∘ₗ T ∘ₗ U.val) :=
  isEffect_conj (K := U.val) hT (le_of_eq U.isUnitary.1)

/-- Independent beta-conjugated input predicate. -/
noncomputable def pre : Assn S (QubitCells (Fin (2 ^ x) ⊕ R)) where
  op σ := LinearMap.adjoint (beta (R := R) x).val ∘ₗ A.op σ ∘ₗ (beta (R := R) x).val
  isEffect σ := conjugated_effect (beta (R := R) x) (A.op σ) (A.isEffect σ)

theorem conjugation_step
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (G : E →ₗ[ℂ] E) (hG : IsUnitary G)
    (U V Q : E →ₗ[ℂ] E) (h : G ∘ₗ U = V) :
    U ∘ₗ Q ∘ₗ LinearMap.adjoint U =
      LinearMap.adjoint G ∘ₗ (V ∘ₗ Q ∘ₗ LinearMap.adjoint V) ∘ₗ G := by
  rw [← h, LinearMap.adjoint_comp]
  calc
    _ = (LinearMap.adjoint G ∘ₗ G) ∘ₗ U ∘ₗ Q ∘ₗ
        LinearMap.adjoint U ∘ₗ (LinearMap.adjoint G ∘ₗ G) := by
      simp only [hG.1, Module.End.one_eq_id, LinearMap.id_comp, LinearMap.comp_id]
    _ = _ := by simp only [LinearMap.comp_assoc]

end Qhl.BKTransformIntervals
