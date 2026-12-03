import Qhl.Logic.Syntax.SubsetProduct
import Qhl.Logic.InitBlock

/-! A system effect beside a computational-basis ancilla. The input effect
is a symbol; the independent ancilla tensor factor remains explicit syntax. -/
namespace Qhl.Syntax
open Finset
open scoped ComplexInnerProductSpace
variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {σ : Type*}

def systemEmbedding : S ↪ S ⊕ A := ⟨Sum.inl, Sum.inl_injective⟩
def ancillaEmbedding : A ↪ S ⊕ A := ⟨Sum.inr, Sum.inr_injective⟩

theorem system_ancilla_union :
    embRange (systemEmbedding (S := S) (A := A)) ∪ embRange ancillaEmbedding = univ := by
  ext i
  cases i <;> simp [embRange, systemEmbedding, ancillaEmbedding]

theorem system_ancilla_disjoint :
    Disjoint (embRange (systemEmbedding (S := S) (A := A))) (embRange ancillaEmbedding) := by
  simp [Finset.disjoint_left, embRange, systemEmbedding, ancillaEmbedding]

def systemIndex (k : QIdx (QubitCells (S ⊕ A)) univ) : QIdx (QubitCells S) univ :=
  fun i => k ⟨Sum.inl i, mem_univ _⟩

def ancillaPattern (k : QIdx (QubitCells (S ⊕ A)) univ) : A → Bool :=
  fun i => k ⟨Sum.inr i, mem_univ _⟩

theorem adjoint_ancEmbed_basis (e : A → Bool) (k : QIdx (QubitCells (S ⊕ A)) univ) :
    LinearMap.adjoint (ancEmbed (L₁ := S) e) (deltav (QubitCells (S ⊕ A)) k) =
      if ancillaPattern k = e then deltav (QubitCells S) (systemIndex k) else 0 := by
  apply PiLp.ext
  intro i
  rw [← Qhl.inner_deltav (QubitCells S) i, LinearMap.adjoint_inner_right,
    Qhl.inner_deltav_right (QubitCells (S ⊕ A)) _ k]
  simp only [ancEmbed_apply]
  change star (if ancillaPattern k = e then
    deltav (QubitCells S) i (systemIndex k) else 0) = _
  by_cases he : ancillaPattern k = e <;> simp [he, deltav_apply, eq_comm]

/-- The tensor effect is exactly the rectangular vacuum embedding, on the
whole Hilbert space rather than only on vacuum input vectors. -/
theorem vacuum_tensor_effect (K : EndM (QubitCells S) univ) :
    castF (QubitCells (S ⊕ A)) system_ancilla_union system_ancilla_union
      (tenf (QubitCells (S ⊕ A))
        (embOp (QubitCells (S ⊕ A)) systemEmbedding univ K)
        (outerLM (deltav (QubitCells (S ⊕ A))
          (fun _ : ↥(embRange (ancillaEmbedding (S := S) (A := A))) => false))
          (deltav (QubitCells (S ⊕ A)) (fun _ => false)))) =
      ancEmbed (L₁ := S) (fun _ : A => false) ∘ₗ K ∘ₗ
        LinearMap.adjoint (ancEmbed (L₁ := S) (fun _ : A => false)) := by
  let D := QubitCells (S ⊕ A)
  let h : embRange (systemEmbedding (S := S) (A := A)) ∪
      embRange ancillaEmbedding = univ := system_ancilla_union
  let rs (k : QIdx D univ) := QIdx.res D subset_union_left (QIdx.cast D h.symm k)
  let ra (k : QIdx D univ) := QIdx.res D subset_union_right (QIdx.cast D h.symm k)
  have hs (k : QIdx D univ) : (embIdxEquiv D systemEmbedding univ).symm (rs k) =
      systemIndex k := embIdxEquiv_symm_restrict systemEmbedding univ
        (fun i => k ⟨i, mem_univ _⟩)
  have ha (k : QIdx D univ) : ra k = (fun _ => false) ↔
      ancillaPattern k = (fun _ => false) := by
    constructor
    · intro hk
      funext i
      exact congrFun hk ⟨Sum.inr i, mem_map_of_mem ancillaEmbedding (mem_univ i)⟩
    · intro hk
      funext i
      obtain ⟨j, _, hj⟩ := mem_map.mp i.property
      rcases i with ⟨i, hi⟩
      change ancillaEmbedding j = i at hj
      subst i
      exact congrFun hk j
  apply linM_ext D
  intro k
  apply PiLp.ext
  intro l
  rw [castF_apply, castH_deltav (QubitCells (S ⊕ A)) h.symm k]
  simp only [tenf_deltav (QubitCells (S ⊕ A)), castH_apply, tenv_apply]
  change (embOp D systemEmbedding univ K (deltav D (rs k)) (rs l)) *
    (outerLM (deltav D (fun _ => false)) (deltav D (fun _ => false))
      (deltav D (ra k)) (ra l)) = _
  rw [embOp_deltav_apply, hs k, hs l]
  simp only [outerLM_apply, PiLp.smul_apply, smul_eq_mul,
    deltav_apply, LinearMap.comp_apply]
  rw [Qhl.inner_deltav D (fun _ => false) (deltav D (ra k)),
    adjoint_ancEmbed_basis (fun _ : A => false) k]
  simp only [deltav_apply, eq_comm (a := (fun _ => false)) (b := ra k)]
  simp only [ha k, ha l]
  by_cases hk : ancillaPattern k = (fun _ => false) <;>
    by_cases hl : ancillaPattern l = (fun _ => false) <;>
    change (K (deltav (QubitCells S) (systemIndex k))) (systemIndex l) *
      ((if ancillaPattern k = (fun _ => false) then 1 else 0) *
        (if ancillaPattern l = (fun _ => false) then 1 else 0)) =
      ((ancEmbed (L₁ := S) (fun _ : A => false))
        (K (if ancillaPattern k = (fun _ => false) then
          deltav (QubitCells S) (systemIndex k) else 0))) l <;>
    simp only [hk, hl, if_true, if_false, mul_one, mul_zero, map_zero, PiLp.zero_apply] <;>
    simp only [ancEmbed_apply] <;>
    change _ = (if ancillaPattern l = (fun _ => false) then _ else 0) <;>
    simp only [hl, if_true, if_false]
  all_goals rfl

noncomputable def vacuumParameter (K : EndM (QubitCells S) univ) (hK : IsEffect K) :
    QuantumPredicate σ (QubitCells (S ⊕ A)) (fun _ => univ) :=
  cast (congrArg (QuantumPredicate σ (QubitCells (S ⊕ A)))
    (funext fun _ => system_ancilla_union))
    (.tensor
      (effectParameter (embRange systemEmbedding)
        (embOp (QubitCells (S ⊕ A)) systemEmbedding univ K)
        (isEffect_embOp systemEmbedding univ hK))
      (subsetProductFormula (embRange ancillaEmbedding) (fun _ _ => q0)))

theorem vacuumParameter_defined (K : EndM (QubitCells S) univ) (hK : IsEffect K) (s : σ) :
    (vacuumParameter (A := A) K hK).Defined s := by
  rw [vacuumParameter, QuantumPredicate.defined_signature_cast
    (funext fun _ : σ => system_ancilla_union (S := S) (A := A))]
  exact ⟨defined_effectParameter _ _ _ s,
    defined_subsetProductFormula _ _ (fun _ _ => norm_q0) s, system_ancilla_disjoint⟩

theorem vacuumParameter_eval (K : EndM (QubitCells S) univ) (hK : IsEffect K) (s : σ) :
    (vacuumParameter (A := A) K hK).eval s =
      ancEmbed (L₁ := S) (fun _ : A => false) ∘ₗ K ∘ₗ
        LinearMap.adjoint (ancEmbed (L₁ := S) (fun _ : A => false)) := by
  have cast_operator {U V : Finset (S ⊕ A)} (h : U = V)
      (B : EndM (QubitCells (S ⊕ A)) U) :
      cast (congrArg (EndM (QubitCells (S ⊕ A))) h) B = castF _ h h B := by
    subst V
    rfl
  rw [vacuumParameter, QuantumPredicate.eval_signature_cast
    (funext fun _ : σ => system_ancilla_union (S := S) (A := A))]
  simp only [QuantumPredicate.eval, eval_effectParameter, eval_subsetProductFormula]
  have hz : prodV (QubitCells (S ⊕ A)) (W := embRange ancillaEmbedding) (fun _ => q0) =
      deltav (QubitCells (S ⊕ A)) (fun _ => false) := prodV_single _ (fun _ => false)
  rw [hz, cast_operator system_ancilla_union]
  exact vacuum_tensor_effect K

end Qhl.Syntax
