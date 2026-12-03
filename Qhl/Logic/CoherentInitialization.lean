import Qhl.Logic.CoherentEmbedding
import Qhl.Logic.InitBlock

/-! Initialization at injected quantum arguments, retaining arbitrary joint
effects on the ambient world. The formulas are finite ancilla-pattern sums. -/
namespace Qhl
open Finset
open scoped ComplexOrder

section General
variable {L' L : Type*} [Fintype L'] [DecidableEq L'] [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)] (emb : L' ↪ L)

theorem initKraus_onReg (S : Finset L') (q : QIdx (fun i => D (emb i)) S) :
    initKraus D (S.map emb) (embIdxEquiv D emb S q) =
      QuantumInstantiation.operator emb (initKraus (fun i => D (emb i)) S q) := by
  rw [initKraus, initKraus, QuantumInstantiation.operator_liftF,
    embOp_outerLM_deltav, embIdxEquiv_default]

/-- The reset sum reindexes along the actual quantum arguments. The ambient
assertion need not be a product effect. -/
theorem Assn.initPre_onReg_op {σT : Type*} (A : Assn σT D)
    (S : σT → Finset L') (σ : σT) :
    (A.initPre (fun σ => (S σ).map emb)).op σ =
      ∑ q : QIdx (fun i => D (emb i)) (S σ),
        LinearMap.adjoint (QuantumInstantiation.operator emb
          (initKraus (fun i => D (emb i)) (S σ) q)) ∘ₗ A.op σ ∘ₗ
        QuantumInstantiation.operator emb (initKraus (fun i => D (emb i)) (S σ) q) := by
  rw [Assn.initPre_op_eq_sum]
  symm
  refine Fintype.sum_equiv (embIdxEquiv D emb (S σ)) _ _ fun q => ?_
  rw [initKraus_onReg]

end General

section Ancilla
variable {S A L : Type*} [Fintype S] [DecidableEq S]
variable [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L]
variable (emb : S ⊕ A ↪ L)

/-- Pattern form of the injected reset axiom, valid for every ambient effect. -/
theorem Assn.initPre_embeddedAncilla_op {σT : Type*}
    (M : Assn σT (QubitCells L)) (σ : σT) :
    (M.initPre (fun _ => (ancCells S A).map emb)).op σ =
      ∑ e : A → Bool,
        QuantumInstantiation.operator (D := QubitCells L) emb
          (ancEmbed (L₁ := S) e ∘ₗ LinearMap.adjoint (ancEmbed (L₁ := S) (fun _ : A => false))) ∘ₗ
        M.op σ ∘ₗ QuantumInstantiation.operator (D := QubitCells L) emb
          (ancEmbed (L₁ := S) (fun _ : A => false) ∘ₗ LinearMap.adjoint (ancEmbed (L₁ := S) e)) := by
  let lift : EndM (QubitCells (S ⊕ A)) univ → EndM (QubitCells L) univ :=
    QuantumInstantiation.operator (D := QubitCells L) emb
  have hsum : (M.initPre (fun _ => (ancCells S A).map emb)).op σ =
      ∑ q : QIdx (QubitCells (S ⊕ A)) (ancCells S A),
        LinearMap.adjoint (lift (initKraus (QubitCells (S ⊕ A)) (ancCells S A) q)) ∘ₗ
          M.op σ ∘ₗ lift (initKraus (QubitCells (S ⊕ A)) (ancCells S A) q) :=
    Assn.initPre_onReg_op (D := QubitCells L) emb M (fun _ => ancCells S A) σ
  refine hsum.trans ?_
  refine Fintype.sum_equiv (ancPatEquiv (L₁ := S) (L₂ := A)) _ _ fun q => ?_
  let E : HS (QubitCells S) univ →ₗ[ℂ] HS (QubitCells (S ⊕ A)) univ :=
    ancEmbed (L₁ := S) (fun _ : A => false)
  let F : HS (QubitCells S) univ →ₗ[ℂ] HS (QubitCells (S ⊕ A)) univ :=
    ancEmbed (L₁ := S) (ancPat q)
  have hreset : initKraus (QubitCells (S ⊕ A)) (ancCells S A) q =
      E ∘ₗ LinearMap.adjoint F := initKraus_ancCells q
  have hstar : LinearMap.adjoint (lift (E ∘ₗ LinearMap.adjoint F)) =
      lift (F ∘ₗ LinearMap.adjoint E) := by
    calc
      _ = lift (LinearMap.adjoint (E ∘ₗ LinearMap.adjoint F)) :=
        (QuantumInstantiation.operator_adjoint (D := QubitCells L) emb
          (E ∘ₗ LinearMap.adjoint F)).symm
      _ = _ := congrArg lift (by rw [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint])
  change LinearMap.adjoint
      (lift (initKraus (QubitCells (S ⊕ A)) (ancCells S A) q)) ∘ₗ M.op σ ∘ₗ
        lift (initKraus (QubitCells (S ⊕ A)) (ancCells S A) q) =
      lift (F ∘ₗ LinearMap.adjoint E) ∘ₗ M.op σ ∘ₗ lift (E ∘ₗ LinearMap.adjoint F)
  rw [hreset, hstar]


end Ancilla

#print axioms initKraus_onReg
#print axioms Assn.initPre_onReg_op
#print axioms Assn.initPre_embeddedAncilla_op

end Qhl
