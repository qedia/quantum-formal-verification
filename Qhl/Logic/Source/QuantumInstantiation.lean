import Qhl.Logic.Subroutine
import Qhl.Logic.KrausDominationEmbedding
import Qhl.Logic.Source.RulesSoundness
import Qhl.Logic.Source.TensorFrame

/-! Injective quantum-variable instantiation into a fixed larger world.
The source classical condition and full definedness predicate are retained.
The ambient complement carries identity, so this is variable instantiation,
not the unrestricted tensor-frame rule with potentially overlapping endpoints.
-/
namespace Qhl
open Finset
open scoped NNReal
universe u
variable {L' L : Type*} [Fintype L'] [DecidableEq L'] [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)]
variable (emb : L' ↪ L)

namespace QuantumInstantiation

/-- Unital operator embedding associated with the actual quantum arguments. -/
noncomputable def operator (K : EndM (fun i => D (emb i)) (univ : Finset L')) :
    EndM D (univ : Finset L) :=
  liftF D (subset_univ (embRange emb)) (embOp D emb univ K)

@[simp] theorem operator_one : operator emb (D := D) 1 = 1 := by
  simp [operator]

@[simp] theorem operator_zero : operator emb (D := D) 0 = 0 := by
  simp [operator]

theorem operator_comp (K J : EndM (fun i => D (emb i)) (univ : Finset L')) :
    operator emb (K ∘ₗ J) = operator emb K ∘ₗ operator emb J := by
  simp only [operator, embOp_comp, liftF_comp]

@[simp] theorem operator_adjoint (K : EndM (fun i => D (emb i)) (univ : Finset L')) :
    operator emb (LinearMap.adjoint K) = LinearMap.adjoint (operator emb K) := by
  simp only [operator, adjoint_liftF, adjoint_embOp]

theorem operator_sum {ι : Type*} (s : Finset ι)
    (K : ι → EndM (fun i => D (emb i)) (univ : Finset L')) :
    operator emb (∑ i ∈ s, K i) = ∑ i ∈ s, operator emb (K i) := by
  simp only [operator, embOp_sum, liftF_sum]

theorem operator_smul (c : ℂ) (K : EndM (fun i => D (emb i)) (univ : Finset L')) :
    operator emb (c • K) = c • operator emb K := by
  unfold operator embOp
  rw [map_smul, liftF_smul]

theorem operator_mono {K J : EndM (fun i => D (emb i)) (univ : Finset L')}
    (h : K ≤ J) : operator emb K ≤ operator emb J := by
  change castF D _ _ (tenf D (embOp D emb univ K) 1) ≤
    castF D _ _ (tenf D (embOp D emb univ J) 1)
  rw [castF_le_castF_iff]
  exact tenf_le_tenf_left (disjoint_embRange_sdiff emb)
    (embOp_mono emb univ h) isEffect_one.isPositive

theorem operator_normalized {ι : Type*} [Fintype ι]
    (K : ι → EndM (fun i => D (emb i)) (univ : Finset L'))
    (hK : ∑ i, LinearMap.adjoint (K i) ∘ₗ K i = 1) :
    ∑ i, LinearMap.adjoint (operator emb (K i)) ∘ₗ operator emb (K i) = 1 := by
  rw [← operator_one emb]
  simpa only [operator_sum, operator_comp, operator_adjoint] using congrArg (operator emb) hK

theorem operator_subnormalized {ι : Type*} [Fintype ι]
    (K : ι → EndM (fun i => D (emb i)) (univ : Finset L'))
    (hK : ∑ i, LinearMap.adjoint (K i) ∘ₗ K i ≤ 1) :
    ∑ i, LinearMap.adjoint (operator emb (K i)) ∘ₗ operator emb (K i) ≤ 1 := by
  simpa only [operator_sum, operator_comp, operator_adjoint, operator_one] using operator_mono emb hK

theorem operator_contractive (J : EndM (fun i => D (emb i)) (univ : Finset L'))
    (hJ : LinearMap.adjoint J ∘ₗ J ≤ 1) :
    LinearMap.adjoint (operator emb J) ∘ₗ operator emb J ≤ 1 := by
  simpa only [operator_comp, operator_adjoint, operator_one] using operator_mono emb hJ

/-- A local operator remains local on the injected support. -/
theorem operator_liftF (S : Finset L') (K : EndM (fun i => D (emb i)) S) :
    operator emb (liftF (fun i => D (emb i)) (subset_univ S) K) =
      liftF D (subset_univ (S.map emb)) (embOp D emb S K) := by
  unfold operator
  rw [← liftF_embOp emb (subset_univ S) (Finset.map_subset_map.mpr (subset_univ S))]
  exact liftF_liftF D _ _ _

theorem disjointOperator_onReg {K : EndM (fun i => D (emb i)) (univ : Finset L')}
    {T : Finset L'} (h : DisjointOperator K T) :
    DisjointOperator (operator emb K) (T.map emb) := by
  obtain ⟨S, f, hd, rfl⟩ := h
  refine ⟨S.map emb, embOp D emb S f, ?_, operator_liftF emb S f⟩
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hy
  exact Finset.disjoint_left.mp hd ha (emb.injective hab ▸ hb)

theorem map_register_image {k : Nat} (r : Fin k → L') :
    (univ.image r).map emb = univ.image (fun i => emb (r i)) := by
  ext x
  simp only [Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨r i, ⟨i, rfl⟩, rfl⟩

theorem krausFrame_onReg {σ : Type*} (P : Prog σ (fun i => D (emb i)))
    (K : σ → EndM (fun i => D (emb i)) (univ : Finset L'))
    (h : P.KrausFrame K) : (P.onReg emb).KrausFrame (fun s => operator emb (K s)) := by
  induction P with
  | skip => trivial
  | assign f => exact fun s => congrArg (operator emb) (h s)
  | init S => exact fun s => disjointOperator_onReg emb (h s)
  | unitary k r U =>
    intro s
    simpa only [map_register_image] using disjointOperator_onReg emb (h s)
  | measure m k r M upd =>
    constructor
    · intro s
      simpa only [map_register_image] using disjointOperator_onReg emb (h.1 s)
    · exact fun i s => congrArg (operator emb) (h.2 i s)
  | seq P Q ihP ihQ => exact ⟨ihP h.1, ihQ h.2⟩
  | ite b P Q ihP ihQ => exact ⟨ihP h.1, ihQ h.2⟩
  | «while» b P ih => exact ih h

theorem parameters_onReg {σ E : Type*} (P : Prog σ (fun i => D (emb i)))
    (f : σ → E) (h : P.PreservesParameters f) : (P.onReg emb).PreservesParameters f := by
  induction P with
  | seq P Q ihP ihQ | ite b P Q ihP ihQ => exact ⟨ihP h.1, ihQ h.2⟩
  | «while» b P ih => exact ih h
  | _ => exact h

/-- Actual renamed primitives access only their injected world. -/
theorem avoids_complement {L' L : Type*}
    [Fintype L'] [DecidableEq L'] [Fintype L] [DecidableEq L]
    {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {σ : Type*} (emb : L' ↪ L) (p : Prog σ (fun i => D (emb i))) :
    (p.onReg emb).AvoidsRegister (fun _ => univ \ embRange emb) := by
  have hm (S : Finset L') : Disjoint (univ \ embRange emb) (S.map emb) :=
    (disjoint_embRange_sdiff emb).symm.mono_right
      (Finset.map_subset_map.mpr (subset_univ S))
  have hr {k : Nat} (r : Fin k → L') :
      Disjoint (univ \ embRange emb) (univ.image (fun j => emb (r j))) := by
    apply (disjoint_embRange_sdiff emb).symm.mono_right
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact mem_map.mpr ⟨r j, mem_univ _, rfl⟩
  induction p with
  | skip => trivial
  | assign f => trivial
  | init S => exact fun s => hm (S s)
  | unitary k r U => exact fun s => hr (r s)
  | measure m k r M upd => exact fun s => hr (r s)
  | seq p q ihp ihq => exact ⟨ihp, ihq⟩
  | ite b p q ihp ihq => exact ⟨ihp, ihq⟩
  | «while» b p ih => exact ih

end QuantumInstantiation

namespace CQAssertion

/-- Typed injective quantum renaming, with identity on the unused world. -/
noncomputable def onReg {σ : Type*} (A : CQAssertion σ (fun i => D (emb i))) :
    CQAssertion σ D where
  classical := A.classical
  defined := A.defined
  quantum := A.quantum.embFrame (1 : EndM D (univ \ embRange emb)) isEffect_one

@[simp] theorem onReg_classical {σ : Type*} (A : CQAssertion σ (fun i => D (emb i))) :
    (A.onReg emb).classical = A.classical := rfl

@[simp] theorem onReg_defined {σ : Type*} (A : CQAssertion σ (fun i => D (emb i))) :
    (A.onReg emb).defined = A.defined := rfl

private theorem assertion_ext {σ : Type*} {A B : CQAssertion σ D}
    (hc : A.classical = B.classical) (hd : A.defined = B.defined)
    (hq : A.quantum = B.quantum) : A = B := by
  cases A; cases B; cases hc; cases hd; cases hq; rfl

/-- Renaming preserves the exact active-domain condition and operator order. -/
theorem domainEntails_onReg {σ : Type*} {A B : CQAssertion σ (fun i => D (emb i))}
    (h : A.DomainEntails B) : (A.onReg emb).DomainEntails (B.onReg emb) := by
  refine ⟨h.1, ?_⟩
  intro s hs
  change (A.quantum.embFrame (1 : EndM D (univ \ embRange emb)) isEffect_one).op s ≤
    (B.quantum.embFrame (1 : EndM D (univ \ embRange emb)) isEffect_one).op s
  rw [Assn.embFrame_op, Assn.embFrame_op, castF_le_castF_iff]
  exact tenf_le_tenf_left (disjoint_embRange_sdiff emb)
    (embOp_mono emb univ (h.2 s hs)) isEffect_one.isPositive

@[simp] theorem onReg_withClassical {σ : Type*}
    (A : CQAssertion σ (fun i => D (emb i))) (φ : σ → Prop) :
    (A.withClassical φ).onReg emb = (A.onReg emb).withClassical φ := rfl

@[simp] theorem onReg_subst {σ : Type*}
    (A : CQAssertion σ (fun i => D (emb i))) (f : σ → σ) :
    (A.subst f).onReg emb = (A.onReg emb).subst f := rfl

@[simp] theorem onReg_mergedGhostPre {σ : Type*}
    (A : CQAssertion σ (fun i => D (emb i))) (b : σ → Bool) (t : σ → Int) :
    (A.mergedGhostPre b t).onReg emb = (A.onReg emb).mergedGhostPre b t := rfl

@[simp] theorem onReg_mergedGhostPost {σ : Type*}
    (A : CQAssertion σ (fun i => D (emb i))) (t : σ → Int) :
    (A.mergedGhostPost t).onReg emb = (A.onReg emb).mergedGhostPost t := rfl

@[simp] theorem onReg_quantumMask {σ : Type*}
    (A : CQAssertion σ (fun i => D (emb i))) (b : σ → Prop) :
    (A.quantumMask b).onReg emb = (A.onReg emb).quantumMask b := by
  apply assertion_ext
  · rfl
  · rfl
  · exact Assn.embFrame_mask (hR := isEffect_one) A.quantum b

@[simp] theorem onReg_initPreSource {σ : Type*}
    (A : CQAssertion σ (fun i => D (emb i))) (S : σ → Finset L') :
    (A.initPreSource S).onReg emb =
      (A.onReg emb).initPreSource (fun s => (S s).map emb) := by
  apply assertion_ext
  · rfl
  · rfl
  · exact Assn.embFrame_initPre (hR := isEffect_one) emb A.quantum S

@[simp] theorem onReg_unitaryPreSource {σ : Type*}
    (A : CQAssertion σ (fun i => D (emb i))) {k : Nat} (r : RegExpr σ L' k)
    (U : ∀ s, UnitaryOp (TSpace (fun i => D (emb i)) (r s))) :
    (A.unitaryPreSource r U).onReg emb =
      (A.onReg emb).unitaryPreSource (fun s i => emb (r s i)) U := by
  apply assertion_ext
  · rfl
  · funext s
    apply propext
    exact and_congr ⟨injective_emb_comp emb, injective_of_emb_comp emb⟩ Iff.rfl
  · exact Assn.embFrame_unitaryPre (hR := isEffect_one) emb A.quantum r U

@[simp] theorem onReg_measureAllPreSource {σ : Type*}
    (A : CQAssertion σ (fun i => D (emb i))) {m k : Nat} (r : RegExpr σ L' k)
    (M : ∀ s, QMeasure m (TSpace (fun i => D (emb i)) (r s)))
    (upd : Fin m → σ → σ) :
    (A.measureAllPreSource r M upd).onReg emb =
      (A.onReg emb).measureAllPreSource (fun s i => emb (r s i)) M upd := by
  apply assertion_ext
  · rfl
  · funext s
    apply propext
    exact and_congr ⟨injective_emb_comp emb, injective_of_emb_comp emb⟩ Iff.rfl
  · exact Assn.embFrame_measurePre (hR := isEffect_one) emb A.quantum r M upd

@[simp] theorem onReg_op {σ : Type*}
    (A : CQAssertion σ (fun i => D (emb i))) (s : σ) :
    (A.onReg emb).quantum.op s = QuantumInstantiation.operator emb (A.quantum.op s) := rfl

@[simp] theorem onReg_onDomain {σ : Type*}
    (A : CQAssertion σ (fun i => D (emb i))) (d : σ → Prop) :
    (A.onDomain d).onReg emb = (A.onReg emb).onDomain d := rfl

@[simp] theorem onReg_krausSubnormalized {σ ι : Type*} [Fintype ι] (φ : σ → Prop)
    (A : ι → CQAssertion σ (fun i => D (emb i)))
    (K : σ → ι → EndM (fun i => D (emb i)) (univ : Finset L'))
    (hK : ∀ s, ∑ i, LinearMap.adjoint (K s i) ∘ₗ K s i ≤ 1) :
    (krausSubnormalized φ A K hK).onReg emb =
      krausSubnormalized φ (fun i => (A i).onReg emb) (fun s i => QuantumInstantiation.operator emb (K s i))
        (fun s => QuantumInstantiation.operator_subnormalized emb (K s) (hK s)) := by
  apply assertion_ext
  · rfl
  · rfl
  · apply Assn.ext
    funext s
    change QuantumInstantiation.operator emb (∑ i, LinearMap.adjoint (K s i) ∘ₗ
      (A i).quantum.op s ∘ₗ K s i) = _
    simp only [QuantumInstantiation.operator_sum, QuantumInstantiation.operator_comp,
      QuantumInstantiation.operator_adjoint, krausSubnormalized, onReg_op]

@[simp] theorem onReg_krausOne {σ : Type*} (φ : σ → Prop)
    (A : CQAssertion σ (fun i => D (emb i)))
    (J : σ → EndM (fun i => D (emb i)) (univ : Finset L'))
    (hJ : ∀ s, LinearMap.adjoint (J s) ∘ₗ J s ≤ 1) :
    (krausOne φ A J hJ).onReg emb =
      krausOne φ (A.onReg emb) (fun s => QuantumInstantiation.operator emb (J s))
        (fun s => QuantumInstantiation.operator_contractive emb (J s) (hJ s)) := by
  apply assertion_ext
  · rfl
  · rfl
  · apply Assn.ext
    funext s
    change QuantumInstantiation.operator emb (∑ _ : Unit, LinearMap.adjoint (J s) ∘ₗ
      A.quantum.op s ∘ₗ J s) = _
    simp only [QuantumInstantiation.operator_sum, QuantumInstantiation.operator_comp,
      QuantumInstantiation.operator_adjoint, krausOne, krausSubnormalized, onReg_op]

@[simp] theorem onReg_convex {σ ι : Type*} [Fintype ι] (φ : σ → Prop)
    (A : ι → CQAssertion σ (fun i => D (emb i)))
    (p : ι → ℝ≥0) (hp : ∑ i, p i ≤ 1) :
    (convex φ A p hp).onReg emb = convex φ (fun i => (A i).onReg emb) p hp := by
  apply assertion_ext
  · rfl
  · rfl
  · apply Assn.ext
    funext s
    change QuantumInstantiation.operator emb (∑ i, (p i : ℂ) • (A i).quantum.op s) = _
    simp only [QuantumInstantiation.operator_sum, QuantumInstantiation.operator_smul,
      convex, onReg_op]

@[simp] theorem onReg_scaled {σ : Type*} (φ : σ → Prop)
    (A : CQAssertion σ (fun i => D (emb i))) (p : ℝ≥0) (hp : p ≤ 1) :
    (scaled φ A p hp).onReg emb = scaled φ (A.onReg emb) p hp := by
  apply assertion_ext
  · rfl
  · rfl
  · apply Assn.ext
    funext s
    change QuantumInstantiation.operator emb ((p : ℂ) • A.quantum.op s) = _
    exact QuantumInstantiation.operator_smul emb (p : ℂ) (A.quantum.op s)

@[simp] theorem onReg_toAssn {σ : Type*}
    (A : CQAssertion σ (fun i => D (emb i))) :
    (A.onReg emb).toAssn = A.toAssn.embFrame (1 : EndM D (univ \ embRange emb)) isEffect_one := by
  exact (Assn.embFrame_mask (hR := isEffect_one) A.quantum _).symm

@[simp] theorem onReg_lazyMask {σ : Type*}
    (A : CQAssertion σ (fun i => D (emb i))) (b : σ → Prop) :
    (A.lazyMask b).onReg emb = (A.onReg emb).lazyMask b := by
  apply assertion_ext
  · rfl
  · rfl
  · exact Assn.embFrame_mask (hR := isEffect_one) A.quantum b

@[simp] theorem onReg_measureExactPreSource {σ : Type*}
    (A : CQAssertion σ (fun i => D (emb i))) {m k : Nat} (r : RegExpr σ L' k)
    (M : ∀ s, QMeasure m (TSpace (fun i => D (emb i)) (r s)))
    (upd : Fin m → σ → σ) :
    (A.measureExactPreSource r M upd).onReg emb =
      (A.onReg emb).measureExactPreSource (fun s i => emb (r s i)) M upd := by
  apply assertion_ext
  · rfl
  · funext s
    exact propext ⟨injective_emb_comp emb, injective_of_emb_comp emb⟩
  · change (A.toAssn.measurePre r M upd).embFrame _ isEffect_one =
      (A.onReg emb).toAssn.measurePre _ M upd
    rw [onReg_toAssn]
    exact Assn.embFrame_measurePre (hR := isEffect_one) emb A.toAssn r M upd

end CQAssertion

/-- Quantum instantiation and classical store transport commute on actual code. -/
theorem Prog.onReg_mapStore {σ τ : Type*} (P : Prog σ (fun i => D (emb i)))
    (l : StoreLens τ σ) :
    (P.mapStore l).onReg emb = (P.onReg emb).mapStore l := by
  induction P with
  | seq P Q ihP ihQ => simp only [Prog.mapStore, Prog.onReg, ihP, ihQ]
  | ite b P Q ihP ihQ => simp only [Prog.mapStore, Prog.onReg, ihP, ihQ]
  | «while» b P ih => simp only [Prog.mapStore, Prog.onReg, ih]
  | _ => rfl

/-- Every source total derivation admits a typed injective quantum instantiation.
This follows the original source proof, including loops and all quantitative
rules; no backend derivation or semantic-validity constructor is used. -/
theorem TotDerivable.onReg {σ : Type u}
    {A B : CQAssertion σ (fun i => D (emb i))}
    {P : Prog σ (fun i => D (emb i))} (h : TotDerivable A P B) :
    TotDerivable (A.onReg emb) (P.onReg emb) (B.onReg emb) := by
  induction h with
  | skip A => exact .skip _
  | assign f A => exact .assign f (A.onReg emb)
  | initProg S A =>
    rw [CQAssertion.onReg_initPreSource]
    exact .initProg _ _
  | unitary r U A =>
    rw [CQAssertion.onReg_unitaryPreSource]
    exact .unitary _ _ _
  | measureAll r M x A =>
    simp only [CQAssertion.onReg_measureAllPreSource]
    exact .measureAll _ _ x _
  | mask b h ih =>
    rw [CQAssertion.onReg_quantumMask] at ih
    exact .mask b ih
  | seq h₁ h₂ ih₁ ih₂ => exact .seq ih₁ ih₂
  | cond b h₁ h₀ ih₁ ih₀ => exact .cond b ih₁ ih₀
  | whileLoop b t hb hBody ihBody =>
    rw [CQAssertion.onReg_mergedGhostPre, CQAssertion.onReg_mergedGhostPost,
      Prog.onReg_mapStore] at ihBody
    exact .whileLoop b t hb ihBody
  | conseqDomain hpre h hpost ih =>
    exact .conseqDomain (CQAssertion.domainEntails_onReg emb hpre) ih
      (CQAssertion.domainEntails_onReg emb hpost)
  | accum2Sub φ ψ A B K hK P hf hd hs ih =>
    simp only [CQAssertion.onReg_krausSubnormalized]
    exact .accum2Sub φ ψ (fun i => (A i).onReg emb) (fun i => (B i).onReg emb)
      (fun s i => QuantumInstantiation.operator emb (K s i))
      (fun s => QuantumInstantiation.operator_subnormalized emb (K s) (hK s)) (P.onReg emb)
      (fun i => QuantumInstantiation.krausFrame_onReg emb P _ (hf i)) hd ih
  | accum1 φ ψ A B K J hK hJ P hf he hd hs ih =>
    simpa only [CQAssertion.kraus_eq_subnormalized,
      CQAssertion.onReg_krausSubnormalized, CQAssertion.onReg_krausOne] using
      (TotDerivable.accum1 φ ψ (fun i => (A i).onReg emb) (B.onReg emb)
      (fun s i => QuantumInstantiation.operator emb (K s i))
      (fun s => QuantumInstantiation.operator emb (J s))
      (fun s => QuantumInstantiation.operator_normalized emb (K s) (hK s))
      (fun s => QuantumInstantiation.operator_contractive emb (J s) (hJ s)) (P.onReg emb)
      (fun i => QuantumInstantiation.krausFrame_onReg emb P _ (hf i)) he
      (fun s i ρ => kraus_domination_embedding emb (K s) (J s) (hK s) (hd s) i ρ) ih)


private theorem liftF_cast_univ {S : Finset L} (e : S = univ) (A : EndM D S) :
    liftF D (subset_univ S) A = castF D e e A := by
  subst S
  rw [castF_rfl]
  apply liftF_injective D (subset_univ (univ : Finset L))
  exact liftF_liftF D _ _ A

private theorem preserves_const {σ E : Type*} (P : Prog σ D) (v : E) :
    P.PreservesParameters (fun _ => v) := by
  induction P <;> simp_all [Prog.PreservesParameters]

/-- A constant effect on the unused register is framed by singleton Accum2.
This theorem retains the actual injected program and total assertion domains. -/
theorem TotDerivable.onRegFrame {σ : Type u}
    {A B : Assn σ (fun i => D (emb i))} {φ ψ : σ → Prop}
    {P : Prog σ (fun i => D (emb i))}
    (h : TotDerivable (CQAssertion.ofAssn A φ) P (CQAssertion.ofAssn B ψ))
    (R : EndM D (univ \ embRange emb)) (hR : IsEffect R) :
    TotDerivable (CQAssertion.ofAssn (A.embFrame R hR) φ)
      (P.onReg emb) (CQAssertion.ofAssn (B.embFrame R hR) ψ) := by
  let C : FrameData D := ⟨univ \ embRange emb, True, R, hR⟩
  have hf : (P.onReg emb).KrausFrame (fun _ => C.liftedFactor) :=
    (P.onReg emb).krausFrame_of_parameters (fun _ : σ => ())
      (fun _ => C.signature) (fun _ => C.factor)
      (preserves_const _ ()) (QuantumInstantiation.avoids_complement emb P)
  have hfactor (Q : Assn σ (fun i => D (emb i))) (s : σ) :
      (Q.embFrame R hR).op s = LinearMap.adjoint C.liftedFactor ∘ₗ
        QuantumInstantiation.operator emb (Q.op s) ∘ₗ C.liftedFactor := by
    rw [FrameData.liftedFactor, QuantumInstantiation.operator,
      lifted_tensor_factor (disjoint_embRange_sdiff emb), FrameData.factor_spec (D := D) C]
    change castF D (embRange_union_sdiff emb) (embRange_union_sdiff emb)
      (tenf D (embOp D emb univ (Q.op s)) R) = _
    exact (liftF_cast_univ (embRange_union_sdiff emb) _).symm
  refine (TotDerivable.onReg emb h).filterSourceStrict (fun _ => C.liftedFactor)
    (fun _ => C.liftedFactor_contractive) hf _ _
    (fun _ hs => hs) (fun _ _ => Iff.rfl) (fun _ hs => ⟨hs.1, trivial⟩) ?_ ?_
  · intro s _
    exact hfactor A s
  · intro s _
    exact hfactor B s


end Qhl

#print axioms Qhl.TotDerivable.onReg
#print axioms Qhl.TotDerivable.onRegFrame
