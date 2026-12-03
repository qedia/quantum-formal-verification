import Qhl.Logic.Syntax.Affine
import Qhl.Logic.Syntax.Counted

/-! Affine state assertions retain the state and identity as separate operands. -/
namespace Qhl.Syntax
open Finset
open scoped NNReal ComplexOrder
variable {L : Type*} [Fintype L] [DecidableEq L]
  {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Inhabited (D i)] {σ : Type*}

namespace QuantumPredicate

/-- Keep the constructor visible to rule matching; its interpretation laws expose
the weighted implementation without losing the supplied bound proof. -/
@[irreducible] noncomputable def affine (A : QuantumPredicate σ D (fun _ => univ))
    (c d : σ → ℝ) (hc : ∀ s, 0 ≤ c s) (hd : ∀ s, 0 ≤ d s)
    (hcd : ∀ s, c s + d s ≤ 1) : QuantumPredicate σ D (fun _ => univ) :=
  weighted (fun s => ![⟨c s, hc s⟩, ⟨d s, hd s⟩])
    (fun s => by
      rw [Fin.sum_univ_two]
      exact_mod_cast hcd s)
    ![A, .neg (.zero (fun _ => univ))]

@[simp] theorem defined_affine (A : QuantumPredicate σ D (fun _ => univ))
    (c d : σ → ℝ) (hc : ∀ s, 0 ≤ c s) (hd : ∀ s, 0 ≤ d s)
    (hcd : ∀ s, c s + d s ≤ 1) (s : σ) :
    (A.affine c d hc hd hcd).Defined s ↔ A.Defined s := by
  rw [affine, defined_weighted]
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Defined, and_true]

@[simp] theorem eval_affine (A : QuantumPredicate σ D (fun _ => univ))
    (c d : σ → ℝ) (hc : ∀ s, 0 ≤ c s) (hd : ∀ s, 0 ≤ d s)
    (hcd : ∀ s, c s + d s ≤ 1) (s : σ) :
    (A.affine c d hc hd hcd).eval s = (c s : ℂ) • A.eval s + (d s : ℂ) • 1 := by
  rw [affine, eval_weighted]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, eval, sub_zero]
  rfl

/-- Affine weights commute with a unitary backward condition. The operand's
full domain is retained, including when its coefficient is zero. -/
theorem affine_unitaryPre {k : ℕ} {r : RegExpr σ L k}
    {U : ∀ s, UnitaryOp (TSpace D (r s))}
    {A B : QuantumPredicate σ D (fun _ => univ)} {φ ψ : σ → Prop}
    {c d : σ → ℝ} {hc : ∀ s, 0 ≤ c s} {hd : ∀ s, 0 ≤ d s}
    {hcd : ∀ s, c s + d s ≤ 1}
    (hAB : (A.toSource φ).DomainEntails ((B.toSource ψ).unitaryPreSource r U)) :
    ((A.affine c d hc hd hcd).toSource φ).DomainEntails
      (((B.affine c d hc hd hcd).toSource ψ).unitaryPreSource r U) := by
  have hb (s : σ) (h : φ s ∧ (A.affine c d hc hd hcd).Defined s) :=
    hAB.1 s ⟨h.1, (defined_affine _ _ _ _ _ _ _).mp h.2⟩
  refine ⟨fun s h => ⟨(hb s h).1, (hb s h).2.1,
    (defined_affine _ _ _ _ _ _ _).mpr (hb s h).2.2⟩, ?_⟩
  intro s h
  have ha := (defined_affine _ _ _ _ _ _ _).mp h.2
  have hi := (hb s h).2.1
  have hq := hAB.2 s ⟨h.1, ha⟩
  change (A.toSource φ).quantum.op s ≤ ((B.toSource ψ).quantum.unitaryPre r U).op s at hq
  rw [toSource_op_of_defined _ _ _ ha, Assn.unitaryPre_op_of_dist _ _ _ hi,
    toSource_op_of_defined _ _ _ (hb s h).2.2] at hq
  change ((A.affine c d hc hd hcd).toSource φ).quantum.op s ≤
    (((B.affine c d hc hd hcd).toSource ψ).quantum.unitaryPre r U).op s
  rw [toSource_op_of_defined _ _ _ h.2, Assn.unitaryPre_op_of_dist _ _ _ hi,
    toSource_op_of_defined _ _ _ ((defined_affine _ _ _ _ _ _ _).mpr (hb s h).2.2)]
  simp only [liftF_self] at hq ⊢
  simpa only [eval_affine, LinearMap.comp_add, LinearMap.add_comp,
    LinearMap.comp_smul, LinearMap.smul_comp, Module.End.one_eq_id, LinearMap.id_comp,
    (isUnitary_regLift ⟨r s, hi⟩ (U s)).1] using
    add_le_add (real_smul_operator_mono hq (hc s))
      (le_refl ((d s : ℂ) • (LinearMap.id : EndM D univ)))

end QuantumPredicate
end Qhl.Syntax
