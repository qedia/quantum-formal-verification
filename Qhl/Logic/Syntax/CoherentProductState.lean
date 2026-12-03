import Qhl.Logic.Syntax.TwoQubitState

/-! Coherent sums need vectors as their operands, not sums of projectors.
These finite nonempty tensor states use only the existing state grammar. -/
namespace Qhl.Syntax.FormalState
open Finset
variable {L : Type*} [Fintype L] [DecidableEq L]
  {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Inhabited (D i)] {σ : Type*}

private theorem tensorUnion_one (S : Fin 1 → Finset L) : S 0 = univ.biUnion S := by
  ext q
  simp only [mem_biUnion, mem_univ, true_and, Fin.exists_fin_one]

private theorem tensorUnion_step {n : ℕ} (S : Fin (n + 1) → Finset L) :
    S 0 ∪ univ.biUnion (fun j : Fin n => S j.succ) = univ.biUnion S := by
  ext q
  simp only [mem_union, mem_biUnion, mem_univ, true_and, Fin.exists_fin_succ]

noncomputable def tensorNonempty : {n : ℕ} → (S : Fin (n + 1) → Finset L) →
    (∀ i, FormalState σ D (fun _ => S i)) →
    FormalState σ D (fun _ => univ.biUnion S)
  | 0, S, v => onSignature (funext fun _ => tensorUnion_one S) (v 0)
  | n + 1, S, v => onSignature (funext fun _ => tensorUnion_step S)
      (.tensor (v 0) (tensorNonempty (fun j : Fin (n + 1) => S j.succ) (fun j => v j.succ)))

@[simp] theorem subst_tensorNonempty {n : ℕ} (S : Fin (n + 1) → Finset L)
    (v : ∀ i, FormalState σ D (fun _ => S i)) (f : σ → σ) :
    (tensorNonempty S v).subst f = tensorNonempty S (fun i => (v i).subst f) := by
  induction n with
  | zero => simp only [tensorNonempty, subst_onSignature]
  | succ n ih => simp only [tensorNonempty, subst_onSignature, subst, ih]

theorem eval_tensorNonempty {n : ℕ} (S : Fin (n + 1) → Finset L)
    (v : ∀ i, FormalState σ D (fun _ => S i)) (s : σ) :
    (tensorNonempty S v).eval s = tenvFamily D S (fun i => (v i).eval s) := by
  induction n with
  | zero =>
    rw [tensorNonempty, eval_cast]
    apply PiLp.ext
    intro k
    simp only [castH_apply, tenvFamily_apply]
    exact (Fin.prod_univ_one (fun i : Fin 1 =>
      (v i).eval s (QIdx.res D (subset_biUnion_of_mem S (mem_univ i)) k))).symm
  | succ n ih =>
    rw [tensorNonempty, eval_cast]
    change castH D _ (tenv D _ ((tensorNonempty _ _).eval s)) = _
    rw [ih]
    exact tenvFamily_succ D S (fun i => (v i).eval s) (tensorUnion_step S)

theorem exists_tensorNonempty {n : ℕ} (S : Fin (n + 1) → Finset L)
    (v : ∀ i, FormalState σ D (fun _ => S i)) (s : σ)
    (hv : ∀ i, (v i).Exists s) (hS : Pairwise (Function.onFun Disjoint S)) :
    (tensorNonempty S v).Exists s := by
  induction n with
  | zero =>
    rw [tensorNonempty, exists_cast]
    exact hv 0
  | succ n ih =>
    rw [tensorNonempty, exists_cast]
    refine ⟨hv 0, ih _ _ (fun i => hv i.succ)
      (fun i j hij => hS (fun h => hij (Fin.succ_injective _ h))), ?_⟩
    rw [Finset.disjoint_left]
    intro q hq hrest
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hrest
    exact (Finset.disjoint_left.mp
      (hS (show (0 : Fin (n + 2)) ≠ i.succ from fun h => Fin.succ_ne_zero i h.symm))) hq hi

private theorem finSingletonUnion (n : ℕ) :
    univ.biUnion (fun i : Fin n => {i}) = (univ : Finset (Fin n)) := by
  ext q
  simp

/-- A nonempty qubit tensor, retaining each local coherent-state operand.
The selected Fourier and cluster programs already require positive width. -/
noncomputable def qubitProduct (n : ℕ) [NeZero n] (ψ : σ → Fin n → 𝕢) :
    FormalState σ (QubitD n) (fun _ => univ) :=
  match n, NeZero.ne n with
  | 0, h => (h rfl).elim
  | m + 1, _ => onSignature (funext fun _ => finSingletonUnion (m + 1))
      (tensorNonempty (fun i => {i}) (fun i => localVector i ψ))

@[simp] theorem subst_qubitProduct (n : ℕ) [NeZero n]
    (ψ : σ → Fin n → 𝕢) (f : σ → σ) :
    (qubitProduct n ψ).subst f = qubitProduct n (ψ ∘ f) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => simp only [qubitProduct, subst_onSignature, subst_tensorNonempty, subst_localVector]

theorem eval_qubitProduct (n : ℕ) [NeZero n] (ψ : σ → Fin n → 𝕢) (s : σ) :
    (qubitProduct n ψ).eval s = prodV (QubitD n) (W := univ) (ψ s) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [qubitProduct, eval_cast, eval_tensorNonempty]
    apply PiLp.ext
    intro k
    simp only [castH_apply, tenvFamily_apply, eval_localVector, singleton_product_apply,
      prodV_apply]
    exact (Finset.prod_coe_sort univ (fun i : Fin (n + 1) => ψ s i (k ⟨i, mem_univ i⟩))).symm

theorem exists_qubitProduct (n : ℕ) [NeZero n] (ψ : σ → Fin n → 𝕢) (s : σ) :
    (qubitProduct n ψ).Exists s := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [qubitProduct, exists_cast]
    apply exists_tensorNonempty
    · intro i
      exact exists_localVector i ψ s
    · intro i j hij
      simpa only [disjoint_singleton_left, mem_singleton] using hij

theorem eval_indexedSum {ι : Type*} [Fintype ι] {S : σ → Finset L}
    (coeff : ι → σ → ℂ) (children : ι → FormalState σ D S) (s : σ) :
    (indexedSum coeff children).eval s = ∑ i, coeff i s • (children i).eval s := by
  simp only [indexedSum, eval]
  exact (Fintype.equivFin ι).symm.sum_comp (fun i => coeff i s • (children i).eval s)

theorem exists_indexedSum {ι : Type*} [Fintype ι] {S : σ → Finset L}
    (coeff : ι → σ → ℂ) (children : ι → FormalState σ D S) (s : σ)
    (h : ∀ i, (children i).Exists s) : (indexedSum coeff children).Exists s :=
  fun i => h ((Fintype.equivFin ι).symm i)

/-- Coherent vector addition preserves interference between the tensor children. -/
noncomputable def productSum (n : ℕ) [NeZero n] {ι : Type*} [Fintype ι]
    (coeff : ι → σ → ℂ) (fam : ι → σ → Fin n → 𝕢) :
    FormalState σ (QubitD n) (fun _ => univ) :=
  indexedSum coeff (fun i => qubitProduct n (fam i))

@[simp] theorem subst_productSum (n : ℕ) [NeZero n] {ι : Type*} [Fintype ι]
    (coeff : ι → σ → ℂ) (fam : ι → σ → Fin n → 𝕢) (f : σ → σ) :
    (productSum n coeff fam).subst f =
      productSum n (fun i => coeff i ∘ f) (fun i => fam i ∘ f) := by
  simp only [productSum, subst_indexedSum, subst_qubitProduct]

theorem eval_productSum (n : ℕ) [NeZero n] {ι : Type*} [Fintype ι]
    (coeff : ι → σ → ℂ) (fam : ι → σ → Fin n → 𝕢) (s : σ) :
    (productSum n coeff fam).eval s =
      ∑ i, coeff i s • prodV (QubitD n) (W := univ) (fam i s) := by
  rw [productSum, eval_indexedSum]
  simp only [eval_qubitProduct]

@[simp↓] theorem exists_productSum (n : ℕ) [NeZero n] {ι : Type*} [Fintype ι]
    (coeff : ι → σ → ℂ) (fam : ι → σ → Fin n → 𝕢) (s : σ) :
    (productSum n coeff fam).Exists s :=
  exists_indexedSum coeff _ s (fun i => exists_qubitProduct n (fam i) s)

/-- A mathematical vector expressed in the computational basis. -/
noncomputable def qubitVector (n : ℕ) [NeZero n]
    (v : σ → HS (QubitD n) univ) : FormalState σ (QubitD n) (fun _ => univ) :=
  FormalState.productSum n (fun m s => v s m)
    (fun m _ i => qbit (m ⟨i, mem_univ i⟩))

@[simp↓] theorem exists_qubitVector (n : ℕ) [NeZero n]
    (v : σ → HS (QubitD n) univ) (s : σ) : (qubitVector n v).Exists s :=
  exists_productSum _ _ _ _

@[simp↓] theorem eval_qubitVector (n : ℕ) [NeZero n]
    (v : σ → HS (QubitD n) univ) (s : σ) : (qubitVector n v).eval s = v s := by
  rw [qubitVector, eval_productSum]
  conv_rhs => rw [dec_dv (QubitD n) (v s)]
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  exact prodV_single (QubitD n) (fun i => m ⟨i, mem_univ i⟩)

@[simp] theorem defined_qubitVector (n : ℕ) [NeZero n]
    (v : σ → HS (QubitD n) univ) (hv : ∀ s, ‖v s‖ = 1) (s : σ) :
    (qubitVector n v).Defined s :=
  ⟨FormalState.exists_productSum _ _ _ _, by rw [eval_qubitVector]; exact hv s⟩

/-- The existing nonempty tensor construction at any positive finite width. -/
private noncomputable def tensorPositive (n : ℕ) [NeZero n]
    (S : Fin n → Finset L) (v : ∀ i, FormalState σ D (fun _ => S i)) :
    FormalState σ D (fun _ => univ.biUnion S) :=
  match n, NeZero.ne n, S, v with
  | 0, h, _, _ => (h rfl).elim
  | m + 1, _, S, v => tensorNonempty S v

private theorem eval_tensorPositive (n : ℕ) [NeZero n]
    (S : Fin n → Finset L) (v : ∀ i, FormalState σ D (fun _ => S i)) (s : σ) :
    (tensorPositive n S v).eval s = tenvFamily D S (fun i => (v i).eval s) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact eval_tensorNonempty S v s

private theorem exists_tensorPositive (n : ℕ) [NeZero n]
    (S : Fin n → Finset L) (v : ∀ i, FormalState σ D (fun _ => S i)) (s : σ)
    (hv : ∀ i, (v i).Exists s) (hS : Pairwise (Function.onFun Disjoint S)) :
    (tensorPositive n S v).Exists s := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact exists_tensorNonempty S v s hv hS

/-- A coherent product over arbitrary nonempty finite cell labels. -/
noncomputable def cellProduct [Nonempty L]
    (ψ : σ → ∀ i, EuclideanSpace ℂ (D i)) : FormalState σ D (fun _ => univ) :=
  onSignature (funext fun _ => productSignature_full (L := L))
    (tensorPositive (Fintype.card L)
      (fun j => {((Fintype.equivFin L).symm j)})
      (fun j => localVector ((Fintype.equivFin L).symm j) ψ))

theorem eval_cellProduct [Nonempty L]
    (ψ : σ → ∀ i, EuclideanSpace ℂ (D i)) (s : σ) :
    (cellProduct ψ).eval s = prodV D (W := univ) (ψ s) := by
  rw [cellProduct, eval_cast, eval_tensorPositive]
  exact localTensor_eq_product ψ s

theorem exists_cellProduct [Nonempty L]
    (ψ : σ → ∀ i, EuclideanSpace ℂ (D i)) (s : σ) :
    (cellProduct ψ).Exists s := by
  rw [cellProduct, exists_cast]
  apply exists_tensorPositive
  · intro i
    exact exists_localVector _ ψ s
  · intro i j hij
    simpa only [disjoint_singleton_left, mem_singleton] using
      (fun h => hij ((Fintype.equivFin L).symm.injective h))

/-- The computational-basis construction of `qubitVector`, with arbitrary
nonempty finite cell labels and local dimensions. Vectors remain mathematical
parameters; the assertion retains a pure-state constructor. -/
noncomputable def vector [Nonempty L] (v : σ → HS D univ) :
    FormalState σ D (fun _ => univ) :=
  indexedSum (fun m s => v s m)
    (fun m => cellProduct (fun _ i => EuclideanSpace.single (m ⟨i, mem_univ i⟩) 1))

@[simp↓] theorem exists_vector [Nonempty L] (v : σ → HS D univ) (s : σ) :
    (vector v).Exists s :=
  exists_indexedSum _ _ s (fun _ => exists_cellProduct _ s)

theorem eval_vector [Nonempty L] (v : σ → HS D univ) (s : σ) :
    (vector v).eval s = v s := by
  rw [vector, eval_indexedSum]
  simp only [eval_cellProduct]
  conv_rhs => rw [dec_dv D (v s)]
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  exact prodV_single D (fun i => m ⟨i, mem_univ i⟩)

theorem defined_vector [Nonempty L] (v : σ → HS D univ)
    (hv : ∀ s, ‖v s‖ = 1) (s : σ) : (vector v).Defined s :=
  ⟨exists_vector v s, by rw [eval_vector]; exact hv s⟩

end Qhl.Syntax.FormalState
