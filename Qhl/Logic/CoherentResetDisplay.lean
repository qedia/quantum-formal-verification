import Qhl.Logic.CoherentInitialization

/-! Closed initialized coherent predicates, including arbitrary joint effects
with untouched references. The finite pattern sum is ancilla-identity
amplification of the vacuum-compressed system/reference predicate. -/
namespace Qhl
open Finset

section ResetAlgebra
variable {E F I : Type*} [Fintype I]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
private theorem coherentEffect_normalized_sum (R : I → F →ₗ[ℂ] F)
    (C : E →ₗ[ℂ] F) (W : I → E →ₗ[ℂ] F)
    (hstep : ∀ i, R i ∘ₗ C = W i)
    (hnorm : (∑ i, R i ∘ₗ LinearMap.adjoint (R i)) = 1)
    (K : E →ₗ[ℂ] E) (δ : ℝ) (complemented : Bool) :
    (∑ i, R i ∘ₗ coherentEffect K C δ complemented ∘ₗ LinearMap.adjoint (R i)) =
      (((1 + δ)⁻¹ : ℝ) : ℂ) •
        (if complemented then 1 - ∑ i, W i ∘ₗ K ∘ₗ LinearMap.adjoint (W i)
         else ∑ i, W i ∘ₗ K ∘ₗ LinearMap.adjoint (W i)) +
      ((δ / (1 + δ) : ℝ) : ℂ) • 1 := by
  have hsand (i : I) :
      R i ∘ₗ (C ∘ₗ K ∘ₗ LinearMap.adjoint C) ∘ₗ LinearMap.adjoint (R i) =
        W i ∘ₗ K ∘ₗ LinearMap.adjoint (W i) := by
    have hadj : LinearMap.adjoint C ∘ₗ LinearMap.adjoint (R i) =
        LinearMap.adjoint (W i) := by
      simpa only [LinearMap.adjoint_comp] using congrArg LinearMap.adjoint (hstep i)
    calc
      _ = (R i ∘ₗ C) ∘ₗ K ∘ₗ (LinearMap.adjoint C ∘ₗ LinearMap.adjoint (R i)) := by
        simp only [LinearMap.comp_assoc]
      _ = _ := by rw [hstep, hadj]
  have hone (i : I) :
      R i ∘ₗ (1 : F →ₗ[ℂ] F) ∘ₗ LinearMap.adjoint (R i) =
        R i ∘ₗ LinearMap.adjoint (R i) := by
    rw [Module.End.one_eq_id, LinearMap.id_comp]
  cases complemented <;>
    simp only [coherentEffect, Bool.false_eq_true, ↓reduceIte,
      LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_smul, LinearMap.smul_comp,
      LinearMap.comp_sub, LinearMap.sub_comp, hone, hsand,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, hnorm]

end ResetAlgebra

variable {S A L : Type*} [Fintype S] [DecidableEq S]
variable [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L]

namespace QuantumInstantiation

/-- The reset sandwiches of a square-completed coherent cut have a closed
finite-pattern form. The ambient effect K is unrestricted. -/
theorem coherent_reset_sum (emb : S ⊕ A ↪ L)
    (T : HS (QubitCells S) (univ : Finset S) →ₗ[ℂ]
      HS (QubitCells (S ⊕ A)) (univ : Finset (S ⊕ A)))
    (B : EndM (QubitCells S) (univ : Finset S))
    (hB : LinearMap.adjoint (ancEmbed (L₁ := S) (fun _ : A => false)) ∘ₗ T = B)
    (K : EndM (QubitCells L) (univ : Finset L)) (δ : ℝ) (complemented : Bool) :
    let E : HS (QubitCells S) univ →ₗ[ℂ] HS (QubitCells (S ⊕ A)) univ := ancEmbed (L₁ := S) (fun _ : A => false)
    let R : (A → Bool) → EndM (QubitCells L) univ := fun e => operator (D := QubitCells L) emb (ancEmbed (L₁ := S) e ∘ₗ LinearMap.adjoint E)
    let W : (A → Bool) → EndM (QubitCells L) univ := fun e => operator (D := QubitCells L) emb (ancEmbed (L₁ := S) e ∘ₗ B ∘ₗ LinearMap.adjoint E)
    (∑ e : A → Bool, R e ∘ₗ coherentEffect K (squareLift (D := QubitCells L) emb E T) δ complemented ∘ₗ
      LinearMap.adjoint (R e)) =
      (((1 + δ)⁻¹ : ℝ) : ℂ) •
        (if complemented then 1 - ∑ e : A → Bool, W e ∘ₗ K ∘ₗ LinearMap.adjoint (W e)
         else ∑ e : A → Bool, W e ∘ₗ K ∘ₗ LinearMap.adjoint (W e)) +
      ((δ / (1 + δ) : ℝ) : ℂ) • 1 := by
  classical
  dsimp only
  let E : HS (QubitCells S) univ →ₗ[ℂ] HS (QubitCells (S ⊕ A)) univ := ancEmbed (L₁ := S) (fun _ : A => false)
  let R : (A → Bool) → EndM (QubitCells L) univ := fun e => operator (D := QubitCells L) emb (ancEmbed (L₁ := S) e ∘ₗ LinearMap.adjoint E)
  let W : (A → Bool) → EndM (QubitCells L) univ := fun e => operator (D := QubitCells L) emb (ancEmbed (L₁ := S) e ∘ₗ B ∘ₗ LinearMap.adjoint E)
  let C : EndM (QubitCells L) univ := squareLift (D := QubitCells L) emb E T
  change (∑ e : A → Bool, R e ∘ₗ coherentEffect K C δ complemented ∘ₗ LinearMap.adjoint (R e)) =
    (((1 + δ)⁻¹ : ℝ) : ℂ) •
      (if complemented then 1 - ∑ e : A → Bool, W e ∘ₗ K ∘ₗ LinearMap.adjoint (W e)
       else ∑ e : A → Bool, W e ∘ₗ K ∘ₗ LinearMap.adjoint (W e)) +
    ((δ / (1 + δ) : ℝ) : ℂ) • 1
  have hE : LinearMap.adjoint E ∘ₗ E = 1 := by
    refine LinearMap.ext fun v => ?_
    simp only [E, LinearMap.comp_apply, adjoint_ancEmbed_comp, if_pos rfl,
      if_true, Module.End.one_apply]
  have hstep (e : A → Bool) : R e ∘ₗ C = W e := by
    dsimp only [R, C, W, squareLift]
    rw [← operator_comp (D := QubitCells L) emb]
    apply congrArg (operator (D := QubitCells L) emb)
    calc
      _ = ancEmbed (L₁ := S) e ∘ₗ (LinearMap.adjoint E ∘ₗ T) ∘ₗ LinearMap.adjoint E := by
        simp only [LinearMap.comp_assoc]
      _ = _ := by rw [hB]
  have hnorm : (∑ e : A → Bool, R e ∘ₗ LinearMap.adjoint (R e)) = 1 := by
    calc
      _ = ∑ e : A → Bool, operator (D := QubitCells L) emb
          (ancEmbed (L₁ := S) e ∘ₗ LinearMap.adjoint (ancEmbed (L₁ := S) e)) := by
        apply Finset.sum_congr rfl
        intro e _
        dsimp only [R]
        rw [← operator_adjoint (D := QubitCells L) emb,
          ← operator_comp (D := QubitCells L) emb]
        apply congrArg (operator (D := QubitCells L) emb)
        rw [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
        calc
          _ = ancEmbed (L₁ := S) e ∘ₗ (LinearMap.adjoint E ∘ₗ E) ∘ₗ
              LinearMap.adjoint (ancEmbed (L₁ := S) e) := by
            simp only [LinearMap.comp_assoc]
          _ = _ := by rw [hE, Module.End.one_eq_id, LinearMap.id_comp]
      _ = operator (D := QubitCells L) emb (∑ e : A → Bool,
          ancEmbed (L₁ := S) e ∘ₗ LinearMap.adjoint (ancEmbed (L₁ := S) e)) :=
        (operator_sum (D := QubitCells L) emb _ _).symm
      _ = 1 := by rw [sum_ancEmbed_comp_adjoint, operator_one (D := QubitCells L) emb]
  exact coherentEffect_normalized_sum R C W hstep hnorm K δ complemented

end QuantumInstantiation

/-- Closed reset display for the actual injected ancilla initialization.
The only input-cut premise is its independent vacuum compression. -/
theorem Assn.initPre_embeddedCoherent_op (emb : S ⊕ A ↪ L) {σT : Type*}
    (M : Assn σT (QubitCells L)) (σ : σT)
    (T : HS (QubitCells S) (univ : Finset S) →ₗ[ℂ]
      HS (QubitCells (S ⊕ A)) (univ : Finset (S ⊕ A)))
    (B : EndM (QubitCells S) (univ : Finset S))
    (hB : LinearMap.adjoint (ancEmbed (L₁ := S) (fun _ : A => false)) ∘ₗ T = B)
    (K : EndM (QubitCells L) (univ : Finset L)) (δ : ℝ) (complemented : Bool)
    (hM : M.op σ = coherentEffect K
      (QuantumInstantiation.squareLift (D := QubitCells L) emb (ancEmbed (L₁ := S) (fun _ : A => false)) T)
      δ complemented) :
    let E : HS (QubitCells S) univ →ₗ[ℂ] HS (QubitCells (S ⊕ A)) univ := ancEmbed (L₁ := S) (fun _ : A => false)
    let W : (A → Bool) → EndM (QubitCells L) univ := fun e => QuantumInstantiation.operator (D := QubitCells L) emb
      (ancEmbed (L₁ := S) e ∘ₗ B ∘ₗ LinearMap.adjoint E)
    (M.initPre (fun _ => (ancCells S A).map emb)).op σ =
      (((1 + δ)⁻¹ : ℝ) : ℂ) •
        (if complemented then 1 - ∑ e : A → Bool, W e ∘ₗ K ∘ₗ LinearMap.adjoint (W e)
         else ∑ e : A → Bool, W e ∘ₗ K ∘ₗ LinearMap.adjoint (W e)) +
      ((δ / (1 + δ) : ℝ) : ℂ) • 1 := by
  let E : HS (QubitCells S) univ →ₗ[ℂ] HS (QubitCells (S ⊕ A)) univ :=
    ancEmbed (L₁ := S) (fun _ : A => false)
  have hstar (e : A → Bool) :
      LinearMap.adjoint (QuantumInstantiation.operator (D := QubitCells L) emb
        (ancEmbed (L₁ := S) e ∘ₗ LinearMap.adjoint E)) =
      QuantumInstantiation.operator (D := QubitCells L) emb
        (E ∘ₗ LinearMap.adjoint (ancEmbed (L₁ := S) e)) := by
    rw [← QuantumInstantiation.operator_adjoint (D := QubitCells L) emb,
      LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
  let R : (A → Bool) → EndM (QubitCells L) univ := fun e =>
    QuantumInstantiation.operator (D := QubitCells L) emb
      (ancEmbed (L₁ := S) e ∘ₗ LinearMap.adjoint E)
  have hreset : (M.initPre (fun _ => (ancCells S A).map emb)).op σ =
      ∑ e : A → Bool, R e ∘ₗ M.op σ ∘ₗ LinearMap.adjoint (R e) := by
    refine (Assn.initPre_embeddedAncilla_op emb M σ).trans ?_
    apply Finset.sum_congr rfl
    intro e _
    exact congrArg (fun Z : EndM (QubitCells L) univ => R e ∘ₗ M.op σ ∘ₗ Z)
      (hstar e).symm
  rw [hreset, hM]
  exact QuantumInstantiation.coherent_reset_sum emb T B hB K δ complemented

#print axioms QuantumInstantiation.coherent_reset_sum
#print axioms Assn.initPre_embeddedCoherent_op

end Qhl
