import Qhl.Logic.Subroutine
import Qhl.Logic.Source.RegisterDomination

/-! Complete preservation of the Accum1 singleton-domination premise,
including a singular or zero dominating operator. -/
namespace Qhl
open Finset
open scoped ComplexOrder ComplexInnerProductSpace

/-- Pure-input domination implies that K factors through the range of J,
where it preserves every ray and therefore acts by one scalar. -/
private theorem proportional_of_domination
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (K J : V →ₗ[ℂ] V)
    (hdom : ∀ R : V →ₗ[ℂ] V, R.IsPositive →
      K ∘ₗ R ∘ₗ LinearMap.adjoint K ≤ J ∘ₗ R ∘ₗ LinearMap.adjoint J) :
    ∃ a : ℂ, K = a • J := by
  have ray (v : V) : ∃ b : ℂ, b • J v = K v := by
    have h := hdom (outerLM v v) (isPositive_outerLM_self v)
    have hx (T : V →ₗ[ℂ] V) : T ∘ₗ outerLM v v ∘ₗ LinearMap.adjoint T =
        outerLM (T v) (T v) := by
      simpa only [LinearMap.adjoint_adjoint] using
        adjoint_comp_outerLM_comp (LinearMap.adjoint T) v v
    rw [hx, hx] at h
    exact Submodule.mem_span_singleton.mp (mem_span_of_outerLM_le h)
  have fiber {v w : V} (h : J v = J w) : K v = K w := by
    obtain ⟨b, hb⟩ := ray (v - w)
    simpa [map_sub, h, sub_eq_zero] using hb.symm
  obtain ⟨g, hg⟩ := J.rangeRestrict.exists_rightInverse_of_surjective J.range_rangeRestrict
  have section_eq (y : LinearMap.range J) : J (g y) = y := by
    exact congrArg Subtype.val (LinearMap.congr_fun hg y)
  let C : LinearMap.range J →ₗ[ℂ] LinearMap.range J :=
    (K ∘ₗ g).codRestrict _ (fun y => by
      obtain ⟨b, hb⟩ := ray (g y)
      exact ⟨b • g y, by simpa using hb⟩)
  obtain ⟨a, ha⟩ : ∃ a : ℂ, C = a • 1 := by
    apply LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
    intro y hy
    obtain ⟨b, hb⟩ := ray (g y)
    have he : b • y = C y := Subtype.ext (by
      change b • (y : V) = K (g y)
      simpa only [section_eq] using hb)
    have hz := (LinearIndependent.pair_iff.mp hy) b (-1) (by simp [he])
    norm_num at hz
  refine ⟨a, LinearMap.ext fun v => ?_⟩
  have he := congrArg Subtype.val (LinearMap.congr_fun ha (J.rangeRestrict v))
  exact (fiber (section_eq (J.rangeRestrict v))).symm.trans he

/-- Domination by a single operator persists under scalar-compatible transport. -/
theorem conj_le_map_of_domination
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (K J : V →ₗ[ℂ] V)
    (hdom : ∀ R : V →ₗ[ℂ] V, R.IsPositive →
      K ∘ₗ R ∘ₗ LinearMap.adjoint K ≤ J ∘ₗ R ∘ₗ LinearMap.adjoint J)
    (F : (V →ₗ[ℂ] V) → (W →ₗ[ℂ] W))
    (hF : ∀ (a : ℂ) (T : V →ₗ[ℂ] V), F (a • T) = a • F T)
    (R : W →ₗ[ℂ] W) (hR : R.IsPositive) :
    F K ∘ₗ R ∘ₗ LinearMap.adjoint (F K) ≤ F J ∘ₗ R ∘ₗ LinearMap.adjoint (F J) := by
  obtain ⟨a, rfl⟩ := proportional_of_domination K J hdom
  by_cases hj : J = 0
  · simp [hj]
  obtain ⟨v, hv⟩ : ∃ v, J v ≠ 0 := by
    by_contra! h
    exact hj (LinearMap.ext h)
  have hx : J ∘ₗ outerLM v v ∘ₗ LinearMap.adjoint J = outerLM (J v) (J v) := by
    simpa only [LinearMap.adjoint_adjoint] using
      adjoint_comp_outerLM_comp (LinearMap.adjoint J) v v
  have hn : outerLM (J v) (J v) ≠ 0 := by
    intro hz
    have ht := LinearMap.congr_fun hz (J v)
    simp [outerLM_apply, hv] at ht
  have h := hdom (outerLM v v) (isPositive_outerLM_self v)
  rw [conj_smul_op, hx, LinearMap.le_def] at h
  have hgap := ((isPositive_outerLM_self (J v)).isPositive_smul_iff hn).mp
    (by simpa only [sub_smul, one_smul] using h :
      ((1 - a * starRingEnd ℂ a) • outerLM (J v) (J v)).IsPositive)
  rw [hF, conj_smul_op, LinearMap.le_def]
  simpa only [sub_smul, one_smul] using (hR.conj_adjoint (F J)).smul_of_nonneg hgap

/-- Normalized-family specialization. -/
theorem conj_le_map_of_normalized_domination
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {ι : Type*} [Fintype ι]
    (K : ι → V →ₗ[ℂ] V) (J : V →ₗ[ℂ] V)
    (_hK : ∑ i, LinearMap.adjoint (K i) ∘ₗ K i = 1)
    (hdom : ∀ i (R : V →ₗ[ℂ] V), R.IsPositive →
      K i ∘ₗ R ∘ₗ LinearMap.adjoint (K i) ≤ J ∘ₗ R ∘ₗ LinearMap.adjoint J)
    (F : (V →ₗ[ℂ] V) → (W →ₗ[ℂ] W))
    (hF : ∀ (a : ℂ) (T : V →ₗ[ℂ] V), F (a • T) = a • F T)
    (i : ι) (R : W →ₗ[ℂ] W) (hR : R.IsPositive) :
    F (K i) ∘ₗ R ∘ₗ LinearMap.adjoint (F (K i)) ≤
      F J ∘ₗ R ∘ₗ LinearMap.adjoint (F J) :=
  conj_le_map_of_domination (K i) J (hdom i) F hF R hR

variable {L' L : Type*} [Fintype L'] [DecidableEq L'] [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)]

omit [∀ i, Inhabited (D i)] in
/-- Injective register embedding preserves the complete Accum1 density premise.
PDensity in this source calculus stores every positive operator; no trace bound
or normalization is silently required when extracting the small-world premise. -/
theorem kraus_domination_embedding_sub (emb : L' ↪ L) {ι : Type*} [Fintype ι]
    (K : ι → EndM (fun i => D (emb i)) (univ : Finset L'))
    (J : EndM (fun i => D (emb i)) (univ : Finset L'))
    (hdom : ∀ i (ρ : PDensity (fun i => D (emb i))),
      (ρ.conj (K i)).op ≤ (ρ.conj J).op)
    (i : ι) (ρ : PDensity D) :
    (ρ.conj (liftF D (subset_univ (embRange emb)) (embOp D emb univ (K i)))).op ≤
      (ρ.conj (liftF D (subset_univ (embRange emb)) (embOp D emb univ J))).op := by
  apply conj_le_map_of_domination (K i) J
    (fun R hR => hdom i ⟨R, hR⟩)
    (fun T => liftF D (subset_univ (embRange emb)) (embOp D emb univ T)) ?_ ρ.op ρ.pos
  intro a T
  unfold embOp
  rw [map_smul, liftF_smul]

/-- Normalized-family specialization of the complete register embedding. -/
theorem kraus_domination_embedding (emb : L' ↪ L) {ι : Type*} [Fintype ι]
    (K : ι → EndM (fun i => D (emb i)) (univ : Finset L'))
    (J : EndM (fun i => D (emb i)) (univ : Finset L'))
    (_hK : ∑ i, LinearMap.adjoint (K i) ∘ₗ K i = 1)
    (hdom : ∀ i (ρ : PDensity (fun i => D (emb i))),
      (ρ.conj (K i)).op ≤ (ρ.conj J).op)
    (i : ι) (ρ : PDensity D) :
    (ρ.conj (liftF D (subset_univ (embRange emb)) (embOp D emb univ (K i)))).op ≤
      (ρ.conj (liftF D (subset_univ (embRange emb)) (embOp D emb univ J))).op :=
  kraus_domination_embedding_sub emb K J hdom i ρ

end Qhl
