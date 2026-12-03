import Qhl.Logic.Source.BasicDerived
import Qhl.Program.PreservesParameters

/-! # Classical invariance by singleton accumulation

The derivation uses strict consequence, strict masking, and singleton Accum2.
Every operand domain is retained. In particular, exposing the postpredicate's
domain uses Mask; it does not assume that domain from its classical condition.
-/

namespace Qhl
open Finset
variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)] {σT : Type*}

omit [∀ i, Inhabited (D i)] in
private theorem indicator_frame (P : Prog σT D) (η : σT → Prop)
    (hp : P.PreservesParameters η) [DecidablePred η] :
    P.KrausFrame (fun s => if η s then 1 else 0) := by
  have hlocal (s : σT) (T : Finset L) :
      DisjointOperator (D := D) (if η s then 1 else 0) T := by
    refine ⟨∅, if η s then 1 else 0, Finset.disjoint_empty_left _, ?_⟩
    by_cases h : η s <;> simp [h, liftF_one, liftF_zero]
  induction P with
  | skip => trivial
  | assign f => intro s; simp only [hp s]
  | init S => exact fun s => hlocal s _
  | unitary k r U => exact fun s => hlocal s _
  | measure m k r M upd =>
    exact ⟨fun s => hlocal s _, fun i s => by simp only [hp i s]⟩
  | seq P Q ihP ihQ | ite b P Q ihP ihQ => exact ⟨ihP hp.1, ihQ hp.2⟩
  | «while» b P ih => exact ih hp

namespace TotDerivable

/-- Expose the complete postpredicate domain by strict Consequence and Mask. -/
theorem postDefined {A B : CQAssertion σT D} {P : Prog σT D}
    (h : TotDerivable A P B) :
    TotDerivable A P (B.withClassical fun s => B.classical s ∧ B.defined s) := by
  apply TotDerivable.mask B.defined
  refine .conseq (CQAssertion.entails_refl _) h ?_
  refine ⟨fun _ hs => hs, fun s _ => ⟨Iff.rfl, fun hd => ?_⟩⟩
  change B.quantum.op s ≤ (B.quantum.mask B.defined).op s
  rw [Assn.mask_op_of_pos hd]

/-- Classical Invariance derived directly from singleton Accum2. -/
theorem frameClassicalStrict {A B : CQAssertion σT D} {P : Prog σT D}
    (h : TotDerivable A P B) (η : σT → Prop) (hp : P.PreservesParameters η) :
    TotDerivable (A.withClassical fun s => A.classical s ∧ η s) P
      (B.withClassical fun s => B.classical s ∧ η s) := by
  classical
  let ψ := fun s => B.classical s ∧ B.defined s
  let K : σT → Unit → EndM D univ := fun s _ => if η s then 1 else 0
  have hK : ∀ s, ∑ i, LinearMap.adjoint (K s i) ∘ₗ K s i ≤ 1 := by
    intro s
    by_cases hs : η s
    · simp [K, hs, Module.End.one_eq_id]
    · simpa [K, hs, Module.End.one_eq_id] using
        (show (0 : EndM D univ) ≤ 1 from isEffect_one.1)
  have hk := TotDerivable.accum2Sub A.classical ψ
    (fun _ : Unit => A) (fun _ : Unit => B) K hK P
    (fun _ => indicator_frame P η hp) (fun _ hs _ => hs.2)
    (fun _ => h.postDefined)
  have hm : TotDerivable (A.withClassical fun s => A.classical s ∧ η s) P
      ((B.withClassical ψ).quantumMask η) := by
    refine .conseq ?_ hk ?_
    · refine ⟨fun _ hs => hs.1, fun s hs => ⟨by simp [CQAssertion.withClassical,
          CQAssertion.krausSubnormalized], fun _ => ?_⟩⟩
      simp [CQAssertion.withClassical, CQAssertion.krausSubnormalized,
        K, hs.2, Module.End.one_eq_id]
    · refine ⟨fun _ hs => hs, fun s _ => ⟨by simp [CQAssertion.withClassical,
          CQAssertion.krausSubnormalized, CQAssertion.quantumMask], fun _ => ?_⟩⟩
      by_cases hs : η s <;>
        simp [CQAssertion.withClassical, CQAssertion.krausSubnormalized,
          CQAssertion.quantumMask, Assn.mask, K, hs, Module.End.one_eq_id]
  refine .conseq (CQAssertion.entails_refl _) (.mask η hm) ?_
  exact ⟨fun _ hs => ⟨hs.1.1, hs.2⟩, fun _ _ => ⟨Iff.rfl, fun _ => le_rfl⟩⟩

end TotDerivable

namespace ParDerivable

/-- Expose the complete postpredicate domain by strict Consequence and Mask. -/
theorem postDefined {A B : CQAssertion σT D} {P : Prog σT D}
    (h : ParDerivable A P B) :
    ParDerivable A P (B.withClassical fun s => B.classical s ∧ B.defined s) := by
  apply ParDerivable.mask B.defined
  refine .conseq (CQAssertion.entails_refl _) h ?_
  refine ⟨fun _ hs => hs, fun s _ => ⟨Iff.rfl, fun hd => ?_⟩⟩
  change B.quantum.op s ≤ (B.quantum.mask B.defined).op s
  rw [Assn.mask_op_of_pos hd]

/-- Classical Invariance derived directly from singleton Accum2. -/
theorem frameClassicalStrict {A B : CQAssertion σT D} {P : Prog σT D}
    (h : ParDerivable A P B) (η : σT → Prop) (hp : P.PreservesParameters η) :
    ParDerivable (A.withClassical fun s => A.classical s ∧ η s) P
      (B.withClassical fun s => B.classical s ∧ η s) := by
  classical
  let ψ := fun s => B.classical s ∧ B.defined s
  let K : σT → Unit → EndM D univ := fun s _ => if η s then 1 else 0
  have hK : ∀ s, ∑ i, LinearMap.adjoint (K s i) ∘ₗ K s i ≤ 1 := by
    intro s
    by_cases hs : η s
    · simp [K, hs, Module.End.one_eq_id]
    · simpa [K, hs, Module.End.one_eq_id] using
        (show (0 : EndM D univ) ≤ 1 from isEffect_one.1)
  have hk := ParDerivable.accum2 A.classical ψ
    (fun _ : Unit => A) (fun _ : Unit => B) K hK P
    (fun _ => indicator_frame P η hp) (fun _ hs _ => hs.2)
    (fun _ => h.postDefined)
  have hm : ParDerivable (A.withClassical fun s => A.classical s ∧ η s) P
      ((B.withClassical ψ).quantumMask η) := by
    refine .conseq ?_ hk ?_
    · refine ⟨fun _ hs => hs.1, fun s hs => ⟨by simp [CQAssertion.withClassical,
          CQAssertion.krausSubnormalized], fun _ => ?_⟩⟩
      simp [CQAssertion.withClassical, CQAssertion.krausSubnormalized,
        K, hs.2, Module.End.one_eq_id]
    · refine ⟨fun _ hs => hs, fun s _ => ⟨by simp [CQAssertion.withClassical,
          CQAssertion.krausSubnormalized, CQAssertion.quantumMask], fun _ => ?_⟩⟩
      by_cases hs : η s <;>
        simp [CQAssertion.withClassical, CQAssertion.krausSubnormalized,
          CQAssertion.quantumMask, Assn.mask, K, hs, Module.End.one_eq_id]
  refine .conseq (CQAssertion.entails_refl _) (.mask η hm) ?_
  exact ⟨fun _ hs => ⟨hs.1.1, hs.2⟩, fun _ _ => ⟨Iff.rfl, fun _ => le_rfl⟩⟩

end ParDerivable
end Qhl

#print axioms Qhl.TotDerivable.postDefined
#print axioms Qhl.TotDerivable.frameClassicalStrict

#print axioms Qhl.ParDerivable.postDefined
#print axioms Qhl.ParDerivable.frameClassicalStrict
