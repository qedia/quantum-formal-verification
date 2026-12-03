import Qhl.Logic.Source.DomainEntailment
import Qhl.Logic.Source.Convex
import Qhl.Logic.Source.AccumulationOneOrder

/-! Scalar Kraus instances for subprobability sums. -/
namespace Qhl.CQAssertion
open Finset
open scoped NNReal ComplexOrder
variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)] {σ : Type*}

noncomputable def scalarK (p : ℝ≥0) : EndM D (univ : Finset L) :=
  (Real.sqrt (p : ℝ) : ℂ) • 1

omit [∀ i, DecidableEq (D i)] [∀ i, Inhabited (D i)] in
theorem scalarK_adjoint (p : ℝ≥0) : LinearMap.adjoint (scalarK (D := D) p) = scalarK p := by
  rw [scalarK, ← LinearMap.star_eq_adjoint, star_smul]
  simp

omit [∀ i, DecidableEq (D i)] [∀ i, Inhabited (D i)] in
theorem scalarK_conj (p : ℝ≥0) (A : EndM D (univ : Finset L)) :
    LinearMap.adjoint (scalarK p) ∘ₗ A ∘ₗ scalarK p = (p : ℂ) • A := by
  rw [scalarK_adjoint]
  simp only [scalarK, LinearMap.smul_comp, LinearMap.comp_smul, Module.End.one_eq_id,
    LinearMap.id_comp, LinearMap.comp_id, smul_smul, ← Complex.ofReal_mul]
  exact congrArg (fun c : ℝ => (c : ℂ) • A) (Real.mul_self_sqrt (show 0 ≤ (p : ℝ) from p.property))

theorem scalarK_sq (p : ℝ≥0) :
    LinearMap.adjoint (scalarK (D := D) p) ∘ₗ scalarK p = (p : ℂ) • 1 := by
  simpa only [Module.End.one_eq_id, LinearMap.id_comp] using
    scalarK_conj (D := D) p 1

theorem scalarK_bound {ι : Type*} [Fintype ι] (p : ι → ℝ≥0) (hp : ∑ i, p i ≤ 1) :
    ∑ i, LinearMap.adjoint (scalarK (D := D) (p i)) ∘ₗ scalarK (p i) ≤ 1 := by
  simp only [scalarK_sq, ← Finset.sum_smul]
  have h := real_smul_le_real_smul (show ((∑ i, p i : ℝ≥0) : ℝ) ≤ 1 by exact_mod_cast hp)
    (LinearMap.isPositive_one (E := HS D univ))
  simpa using h

theorem scalarK_contractive (p : ℝ≥0) (hp : p ≤ 1) :
    LinearMap.adjoint (scalarK (D := D) p) ∘ₗ scalarK p ≤ 1 := by
  rw [scalarK_sq]
  simpa using real_smul_le_real_smul (show (p : ℝ) ≤ 1 from hp)
    (LinearMap.isPositive_one (E := HS D univ))

theorem scalarK_dominated (p q : ℝ≥0) (hpq : p ≤ q) (ρ : PDensity D) :
    (ρ.conj (scalarK p)).op ≤ (ρ.conj (scalarK q)).op := by
  simpa only [PDensity.conj_op, ← scalarK_conj, scalarK_adjoint] using
    real_smul_le_real_smul (show (p : ℝ) ≤ (q : ℝ) from hpq) ρ.pos

omit [∀ i, Inhabited (D i)] in
theorem scalarK_frame (P : Prog σ D) (p : ℝ≥0) : P.KrausFrame (fun _ => scalarK p) := by
  have localOp (T : Finset L) : DisjointOperator (D := D) (scalarK p) T := by
    refine ⟨∅, (Real.sqrt (p : ℝ) : ℂ) • 1, Finset.disjoint_empty_left _, ?_⟩
    rw [liftF_smul, liftF_one, scalarK]
  induction P with
  | skip => trivial
  | assign => intro; rfl
  | init | unitary => exact fun _ => localOp _
  | measure => exact ⟨fun _ => localOp _, fun _ _ => rfl⟩
  | seq _ _ ih jh | ite _ _ _ ih jh => exact ⟨ih, jh⟩
  | «while» _ _ ih => exact ih

theorem convex_eq_scalarK {ι : Type*} [Fintype ι] (φ : σ → Prop)
    (A : ι → CQAssertion σ D) (p : ι → ℝ≥0) (hp : ∑ i, p i ≤ 1) :
    convex φ A p hp = krausSubnormalized φ A (fun _ i => scalarK (p i))
      (fun _ => scalarK_bound p hp) := by
  unfold convex krausSubnormalized
  congr 1
  apply Assn.ext
  funext s
  simp only [scalarK_conj]

theorem singleton_scalarK_entails_scaled (φ : σ → Prop) (B : CQAssertion σ D)
    (p : ℝ≥0) (hp : p ≤ 1) :
    (krausOne φ B (fun _ => scalarK p) (fun _ => scalarK_contractive p hp)).DomainEntails
      (scaled φ B p hp) := by
  refine ⟨fun _ h => ⟨h.1, h.2 ()⟩, ?_⟩
  intro s _
  change (∑ _ : Unit, LinearMap.adjoint (scalarK p) ∘ₗ B.quantum.op s ∘ₗ scalarK p) ≤ _
  simp only [Fintype.univ_punit, Finset.sum_singleton, scalarK_conj]
  exact le_rfl
end Qhl.CQAssertion
