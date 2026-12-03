import Qhl.Gate.Unitary
import Mathlib.Tactic

/-! Weighted variance of a finite unitary family. This identity is a statement
about independent vectors and operators, without a program or gate sequence. -/
namespace Qhl.LCUCoherent
open scoped ComplexInnerProductSpace
open Finset

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- The centered weighted family has the defect of its mean as its Gram form. -/
theorem weighted_coefficient_inner (w : ι → ℝ) (hw : ∑ i, w i = 1)
    (V : ι → E →ₗ[ℂ] E) (hV : ∀ i, IsUnitary (V i)) (p q r s : E) :
    let H : E →ₗ[ℂ] E := ∑ i, (w i : ℂ) • V i
    (∑ i, (w i : ℂ) *
      ⟪p + (V i - H) r, q + (V i - H) s⟫) =
      ⟪p,q⟫ + ⟪r,s⟫ - ⟪H r,H s⟫ := by
  let H : E →ₗ[ℂ] E := ∑ i, (w i : ℂ) • V i
  change (∑ i, (w i : ℂ) * ⟪p + (V i - H) r, q + (V i - H) s⟫) = _
  have hwc : ∑ i, (w i : ℂ) = 1 := by exact_mod_cast hw
  have hconstant (z : ℂ) : ∑ i, (w i : ℂ) * z = z := by
    rw [← Finset.sum_mul, hwc, one_mul]
  have hright (u v : E) : ∑ i, (w i : ℂ) * ⟪u,V i v⟫ = ⟪u,H v⟫ := by
    simp only [H, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right]
  have hleft (u v : E) : ∑ i, (w i : ℂ) * ⟪V i u,v⟫ = ⟪H u,v⟫ := by
    simp only [H, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner,
      inner_smul_left, Complex.conj_ofReal]
  have hunitary (u v : E) : ∑ i, (w i : ℂ) * ⟪V i u,V i v⟫ = ⟪u,v⟫ := by
    rw [Finset.sum_congr rfl (fun i _ =>
      congrArg (fun z : ℂ => (w i : ℂ) * z) ((hV i).isIsometryOp u v))]
    exact hconstant _
  simp only [LinearMap.sub_apply, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hconstant, hleft, hright, hunitary]
  ring

end Qhl.LCUCoherent
