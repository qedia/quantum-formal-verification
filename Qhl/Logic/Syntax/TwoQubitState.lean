import Qhl.Logic.Syntax.ProductStateBridge
import Qhl.Register.TwoQubits

/-! Two-qubit vectors as tensors of explicit single-cell coherent sums. -/
namespace Qhl.Syntax.FormalState
open Finset
variable {σ : Type*}

/-- Tensor two independently structured cells, reconciling the full signature here. -/
noncomputable def pair (u : FormalState σ (QubitCells Bool) (fun _ => {false}))
    (v : FormalState σ (QubitCells Bool) (fun _ => {true})) :
    FormalState σ (QubitCells Bool) (fun _ => univ) :=
  onSignature
    (funext fun _ => (show ({false} ∪ {true} : Finset Bool) = univ by decide))
    (.tensor u v)

@[simp↓] theorem exists_pair (u : FormalState σ (QubitCells Bool) (fun _ => {false}))
    (v : FormalState σ (QubitCells Bool) (fun _ => {true})) (s : σ) :
    (pair u v).Exists s ↔ u.Exists s ∧ v.Exists s := by
  simp only [pair, exists_cast, exists_tensor,
    show Disjoint ({false} : Finset Bool) {true} by decide, and_true]

@[simp↓] theorem eval_pair_localVector (f g : σ → Bool → 𝕢) (s : σ) :
    (pair (localVector false f) (localVector true g)).eval s =
      TwoQubits.gv (f s false) (g s true) := by
  rw [pair, eval_cast]
  simp only [eval, eval_localVector, TwoQubits.gv]
  convert (prodV_split (QubitCells Bool) (S := {false}) (W := univ)
    (subset_univ _) (TwoQubits.fam (f s false) (g s true))).symm using 1
  congr 2

@[simp↓] theorem eval_pair_superposition_left (a b : σ → ℂ)
    (u v : FormalState σ (QubitCells Bool) (fun _ => {false}))
    (w : FormalState σ (QubitCells Bool) (fun _ => {true})) (s : σ) :
    (pair (.superposition a b u v) w).eval s =
      a s • (pair u w).eval s + b s • (pair v w).eval s := by
  simp only [pair, eval_cast, eval, tenv_add_left, tenv_smul_left, map_add, map_smul]

noncomputable def pairState (u v : σ → 𝕢) :
    FormalState σ (QubitCells Bool) (fun _ => univ) :=
  pair (localVector false (fun s => TwoQubits.fam (u s) (v s)))
    (localVector true (fun s => TwoQubits.fam (u s) (v s)))

@[simp↓] theorem eval_pairState (u v : σ → 𝕢) (s : σ) :
    (pairState u v).eval s = TwoQubits.gv (u s) (v s) := by
  simp only [pairState, eval_pair_localVector, TwoQubits.fam_false, TwoQubits.fam_true]

@[simp↓] theorem exists_pairState (u v : σ → 𝕢) (s : σ) : (pairState u v).Exists s := by
  simp only [pairState, exists_pair, exists_localVector, and_self]

theorem defined_pairState (u v : σ → 𝕢)
    (hu : ∀ s, ‖u s‖ = 1) (hv : ∀ s, ‖v s‖ = 1) (s : σ) :
    (pairState u v).Defined s :=
  ⟨exists_pairState u v s, by rw [eval_pairState]; exact TwoQubits.norm_gv (hu s) (hv s)⟩

end Qhl.Syntax.FormalState

namespace Qhl.Syntax.QuantumPredicate
open Finset TwoQubits
variable {σ : Type*}

/-- A data-state assertion with identity on the unconstrained ancilla. -/
noncomputable def dataState (v : σ → 𝕢) :
    QuantumPredicate σ (QubitCells Bool) (fun _ => univ) :=
  .extend (.state (FormalState.localVector true (fun s => fam q0 (v s))))
    (fun _ => subset_univ _)

theorem defined_dataState (v : σ → 𝕢) (hv : ∀ s, ‖v s‖ = 1) (s : σ) :
    (dataState v).Defined s := by
  apply FormalState.defined_localVector
  intro s i
  cases i
  · exact norm_q0
  · exact hv s

theorem eval_dataState (v : σ → 𝕢) (s : σ) :
    (dataState v).eval s =
      outerLM (gv q0 (v s)) (gv q0 (v s)) +
      outerLM (gv q1 (v s)) (gv q1 (v s)) := by
  apply linM_ext (QubitCells Bool)
  intro k
  apply PiLp.ext
  intro l
  have hres : QIdx.res (QubitCells Bool) (sdiff_subset : univ \ {true} ⊆ univ) l =
      QIdx.res (QubitCells Bool) sdiff_subset k ↔
      l ⟨false, mem_univ _⟩ = k ⟨false, mem_univ _⟩ := by
    constructor
    · intro h
      exact congrFun h ⟨false, by decide⟩
    · intro h
      funext i
      have hi : i.val = false := by
        have := (mem_sdiff.mp i.property).2
        cases hi : i.val <;> simp_all
      cases i with | mk i hi' => cases hi; exact h
  simp only [dataState, eval, FormalState.eval_localVector, liftF_deltav_apply,
    outerLM_apply, PiLp.smul_apply, smul_eq_mul,
    singleton_product_apply, fam_true, LinearMap.add_apply, PiLp.add_apply,
    gv_apply, q0_apply, q1_apply, star_mul', hres]
  simp only [deltav_def, EuclideanSpace.inner_single_right, one_mul, RCLike.star_def]
  simp only [singleton_product_apply, fam_true, gv_apply, q0_apply, q1_apply, star_mul']
  change star ((v s) (k ⟨true, mem_univ _⟩)) * (v s) (l ⟨true, mem_univ _⟩) *
    (if l ⟨false, mem_univ _⟩ = k ⟨false, mem_univ _⟩ then 1 else 0) = _
  cases hk : k ⟨false, mem_univ _⟩ <;>
    cases hl : l ⟨false, mem_univ _⟩ <;> simp [hk, hl]

end Qhl.Syntax.QuantumPredicate
