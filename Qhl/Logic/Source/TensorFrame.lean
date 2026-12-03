import Qhl.Logic.Source.ClassicalFrame
import Qhl.Logic.Source.ClassicalInvariance
import Qhl.Logic.Syntax.Predicate
import Qhl.Logic.EffectFactor
import Qhl.Program.FrameParameters

/-! Tensor framing derived from singleton subnormalized Accum2.
The local factor of the framed effect supplies the sole Kraus operator.
No empty Convex2 derivation, extra source rule, or semantic reflection is used. -/
namespace Qhl
open Finset
open scoped NNReal
variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)] {σT : Type*}

namespace TotDerivable

/-- A single contractive local filter is an Accum2 instance. Both endpoint
assertion domains are retained, including when the filter is zero. -/
theorem filterSource {A B : CQAssertion σT D} {P : Prog σT D}
    (h : TotDerivable A P B)
    (K : σT → EndM D univ)
    (hK : ∀ s, LinearMap.adjoint (K s) ∘ₗ K s ≤ 1)
    (hf : P.KrausFrame K)
    (FA FB : CQAssertion σT D)
    (ha : ∀ s, FA.classical s ∧ FA.defined s → A.classical s ∧ A.defined s)
    (hb : ∀ s, B.classical s ∧ B.defined s → FB.classical s ∧ FB.defined s)
    (hqa : ∀ s, FA.classical s ∧ FA.defined s →
      FA.quantum.op s = LinearMap.adjoint (K s) ∘ₗ A.quantum.op s ∘ₗ K s)
    (hqb : ∀ s, B.classical s ∧ B.defined s →
      FB.quantum.op s = LinearMap.adjoint (K s) ∘ₗ B.quantum.op s ∘ₗ K s) :
    TotDerivable FA P FB := by
  let ψ := fun s => B.classical s ∧ B.defined s
  have hh : TotDerivable A (P) (B.withClassical ψ) :=
    .conseqDomain (CQAssertion.domainEntails_refl _) h
      ⟨fun _ hs => ⟨hs, hs.2⟩, fun _ _ => le_rfl⟩
  have hc := TotDerivable.accum2Sub A.classical ψ (fun _ : Unit => A)
    (fun _ : Unit => B) (fun s _ => K s) (fun s => by simpa using hK s)
    P (fun _ => hf) (fun _ hs _ => hs.2) (fun _ => hh)
  refine .conseqDomain ?_ hc ?_
  · constructor
    · intro s hs
      exact ⟨(ha s hs).1, fun _ => (ha s hs).2⟩
    · intro s hs
      apply le_of_eq
      simpa [CQAssertion.krausSubnormalized] using hqa s hs
  · constructor
    · intro s hs
      exact hb s hs.1
    · intro s hs
      apply le_of_eq
      simpa [CQAssertion.krausSubnormalized] using (hqb s hs.1).symm

/-- Sufficient interface for a local filter when its input domains agree under
the classical precondition. The general active-domain filter rule supplies the proof. -/
theorem filterSourceStrict {A B : CQAssertion σT D} {P : Prog σT D}
    (h : TotDerivable A P B)
    (K : σT → EndM D univ)
    (hK : ∀ s, LinearMap.adjoint (K s) ∘ₗ K s ≤ 1)
    (hf : P.KrausFrame K)
    (FA FB : CQAssertion σT D)
    (ha : ∀ s, FA.classical s → A.classical s)
    (had : ∀ s, FA.classical s → (FA.defined s ↔ A.defined s))
    (hb : ∀ s, B.classical s ∧ B.defined s → FB.classical s ∧ FB.defined s)
    (hqa : ∀ s, FA.classical s ∧ FA.defined s →
      FA.quantum.op s = LinearMap.adjoint (K s) ∘ₗ A.quantum.op s ∘ₗ K s)
    (hqb : ∀ s, B.classical s ∧ B.defined s →
      FB.quantum.op s = LinearMap.adjoint (K s) ∘ₗ B.quantum.op s ∘ₗ K s) :
    TotDerivable FA P FB :=
  h.filterSource K hK hf FA FB
    (fun s hs => ⟨ha s hs.1, (had s hs.1).mp hs.2⟩) hb hqa hqb

end TotDerivable

namespace ParDerivable

/-- A single contractive local filter is an Accum2 instance. Both endpoint
assertion domains are retained, including when the filter is zero. -/
theorem filterSource {A B : CQAssertion σT D} {P : Prog σT D}
    (h : ParDerivable A P B)
    (K : σT → EndM D univ)
    (hK : ∀ s, LinearMap.adjoint (K s) ∘ₗ K s ≤ 1)
    (hf : P.KrausFrame K)
    (FA FB : CQAssertion σT D)
    (ha : ∀ s, FA.classical s ∧ FA.defined s → A.classical s ∧ A.defined s)
    (hb : ∀ s, B.classical s ∧ B.defined s → FB.classical s ∧ FB.defined s)
    (hqa : ∀ s, FA.classical s ∧ FA.defined s →
      FA.quantum.op s = LinearMap.adjoint (K s) ∘ₗ A.quantum.op s ∘ₗ K s)
    (hqb : ∀ s, B.classical s ∧ B.defined s →
      FB.quantum.op s = LinearMap.adjoint (K s) ∘ₗ B.quantum.op s ∘ₗ K s) :
    ParDerivable FA P FB := by
  let ψ := fun s => B.classical s ∧ B.defined s
  have hh : ParDerivable A (P) (B.withClassical ψ) :=
    .conseqDomain (CQAssertion.domainEntails_refl _) h
      ⟨fun _ hs => ⟨hs, hs.2⟩, fun _ _ => le_rfl⟩
  have hc := ParDerivable.accum2 A.classical ψ (fun _ : Unit => A)
    (fun _ : Unit => B) (fun s _ => K s) (fun s => by simpa using hK s)
    P (fun _ => hf) (fun _ hs _ => hs.2) (fun _ => hh)
  refine .conseqDomain ?_ hc ?_
  · constructor
    · intro s hs
      exact ⟨(ha s hs).1, fun _ => (ha s hs).2⟩
    · intro s hs
      apply le_of_eq
      simpa [CQAssertion.krausSubnormalized] using hqa s hs
  · constructor
    · intro s hs
      exact hb s hs.1
    · intro s hs
      apply le_of_eq
      simpa [CQAssertion.krausSubnormalized] using (hqb s hs.1).symm

end ParDerivable

/-- Typed classical dependencies of a possibly partial local frame. Equality
includes its signature, full definedness proposition, and local operator. -/
structure FrameData (D : L → Type*) [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] where
  signature : Finset L
  defined : Prop
  effect : EndM D signature
  isEffect : IsEffect effect

namespace Syntax.QuantumPredicate
variable {T : Signature σT L}

noncomputable abbrev frameData (C : QuantumPredicate σT D T) (s : σT) : FrameData D := by
  classical
  exact ⟨T s, C.Defined s, if h : C.Defined s then C.eval s else 0,
    by split <;> rename_i h
       · exact C.isEffect_eval s h
       · exact isEffect_zero⟩

end Syntax.QuantumPredicate

namespace FrameData

noncomputable def factor (C : FrameData D) : EndM D C.signature :=
  effectFactor (D := D) (S := C.signature) C.effect C.isEffect.1

theorem factor_spec (C : FrameData D) :
    LinearMap.adjoint C.factor ∘ₗ C.factor = C.effect :=
  effectFactor_spec (D := D) (S := C.signature) C.effect C.isEffect.1

noncomputable def liftedFactor (C : FrameData D) : EndM D univ :=
  liftF D (subset_univ C.signature) C.factor

theorem liftedFactor_contractive (C : FrameData D) :
    LinearMap.adjoint C.liftedFactor ∘ₗ C.liftedFactor ≤ 1 := by
  rw [liftedFactor, adjoint_liftF, ← liftF_comp, factor_spec]
  exact ((liftF_isEffect_iff D (subset_univ C.signature) _).mpr C.isEffect).2

end FrameData

namespace Syntax.QuantumPredicate
variable {S T : Signature σT L}

theorem tensor_op_factor (A : QuantumPredicate σT D S)
    (C : QuantumPredicate σT D T) (φ η : σT → Prop) (s : σT)
    (hd : (A.tensor C).Defined s) :
    ((A.tensor C).toSource (fun t => φ t ∧ η t)).quantum.op s =
      LinearMap.adjoint ((C.frameData s).liftedFactor) ∘ₗ
        (A.toSource φ).quantum.op s ∘ₗ (C.frameData s).liftedFactor := by
  rw [toSource_op_of_defined _ _ _ hd, toSource_op_of_defined _ _ _ hd.1]
  change liftF D (subset_univ (S s ∪ T s)) (tenf D (A.eval s) (C.eval s)) = _
  change _ = LinearMap.adjoint (liftF D (subset_univ (T s)) ((C.frameData s).factor)) ∘ₗ
    liftF D (subset_univ (S s)) (A.eval s) ∘ₗ
      liftF D (subset_univ (T s)) ((C.frameData s).factor)
  rw [lifted_tensor_factor (D := D) hd.2.2 (A.eval s) ((C.frameData s).factor),
    FrameData.factor_spec (D := D) (C.frameData s)]
  simp only [frameData, dif_pos hd.2.1, eval]

end Syntax.QuantumPredicate

namespace TotDerivable
open Syntax

/-- Sufficient tensor-frame interface with an explicit post-domain premise.
The original postcondition and preserved classical frame establish the entire
output tensor domain. `quantumFrame` below instead carries the frame domain
through classical Invariance. Both interfaces retain input tensor definedness.
`hp` includes every classical dependency; `hq` checks all actual quantum operands. -/
theorem tensorFrame {S U T : Signature σT L}
    (A : QuantumPredicate σT D S) (B : QuantumPredicate σT D U)
    (C : QuantumPredicate σT D T) {P : Prog σT D} (φ ψ η : σT → Prop)
    (h : TotDerivable (A.toSource φ) P (B.toSource ψ))
    (hη : P.PreservesParameters η)
    (hp : P.PreservesParameters C.frameData)
    (hq : P.AvoidsRegister T)
    (postWD : ∀ s, ψ s ∧ η s ∧ B.Defined s → (B.tensor C).Defined s) :
    TotDerivable ((A.tensor C).toSource (fun s => φ s ∧ η s)) P
      ((B.tensor C).toSource (fun s => ψ s ∧ η s)) := by
  have hc := (h.frameClassicalSource η hη).frameClassicalSource
    C.Defined (hp.comp FrameData.defined)
  let K : σT → EndM D univ := fun s => (C.frameData s).liftedFactor
  have hf : P.KrausFrame K :=
    P.krausFrame_of_parameters C.frameData FrameData.signature
      (fun c => c.factor) hp hq
  refine hc.filterSource K (fun s => (C.frameData s).liftedFactor_contractive) hf
    _ _ ?_ ?_ ?_ ?_
  · intro s hs
    exact ⟨⟨hs.1, hs.2.2.1⟩, hs.2.1⟩
  · intro s hs
    exact ⟨hs.1.1, postWD s ⟨hs.1.1.1, hs.1.1.2, hs.2⟩⟩
  · intro s hs
    exact A.tensor_op_factor C φ η s hs.2
  · intro s hs
    exact B.tensor_op_factor C ψ η s (postWD s ⟨hs.1.1.1, hs.1.1.2, hs.2⟩)

/-- Tensor framing with the frame's own domain carried classically. Disjoint
post signatures then give the definedness of the entire output tensor. -/
theorem tensorFrameLocal {S U T : Signature σT L}
    (A : QuantumPredicate σT D S) (B : QuantumPredicate σT D U)
    (C : QuantumPredicate σT D T) {P : Prog σT D} (φ ψ : σT → Prop)
    (h : TotDerivable (A.toSource φ) P (B.toSource ψ))
    (hp : P.PreservesParameters C.frameData) (hq : P.AvoidsRegister T)
    (hpost : ∀ s, Disjoint (U s) (T s)) :
    TotDerivable ((A.tensor C).toSource (fun s => φ s ∧ C.Defined s)) P
      ((B.tensor C).toSource (fun s => ψ s ∧ C.Defined s)) :=
  tensorFrame A B C φ ψ C.Defined h (hp.comp FrameData.defined) hp hq
    (fun s hd => ⟨hd.2.2, hd.2.1, hpost s⟩)

end TotDerivable

namespace TotDerivable
open Syntax

/-- Full quantum Frame under domain-aware Consequence and strict Mask. -/
theorem quantumFrame {S U T : Signature σT L}
    (A : QuantumPredicate σT D S) (B : QuantumPredicate σT D U)
    (C : QuantumPredicate σT D T) {P : Prog σT D} (φ ψ η : σT → Prop)
    (h : TotDerivable (A.toSource φ) P (B.toSource ψ))
    (hη : P.PreservesParameters η)
    (hp : P.PreservesParameters C.frameData) (hq : P.AvoidsRegister T)
    (hpost : ∀ s, Disjoint (U s) (T s)) :
    TotDerivable ((A.tensor C).toSource (fun s => φ s ∧ η s)) P
      ((B.tensor C).toSource (fun s => ψ s ∧ η s)) := by
  have hc := (h.frameClassicalStrict η hη).frameClassicalStrict
    C.Defined (hp.comp FrameData.defined)
  let K : σT → EndM D univ := fun s => (C.frameData s).liftedFactor
  have hf : P.KrausFrame K :=
    P.krausFrame_of_parameters C.frameData FrameData.signature
      (fun c => c.factor) hp hq
  refine hc.filterSource K (fun s => (C.frameData s).liftedFactor_contractive) hf
    _ _ ?_ ?_ ?_ ?_
  · intro s hs
    exact ⟨⟨hs.1, hs.2.2.1⟩, hs.2.1⟩
  · intro s hs
    exact ⟨hs.1.1, hs.2, hs.1.2, hpost s⟩
  · intro s hs
    exact A.tensor_op_factor C φ η s hs.2
  · intro s hs
    exact B.tensor_op_factor C ψ η s ⟨hs.2, hs.1.2, hpost s⟩

end TotDerivable

namespace ParDerivable
open Syntax

/-- Full quantum Frame under domain-aware Consequence and strict Mask. -/
theorem quantumFrame {S U T : Signature σT L}
    (A : QuantumPredicate σT D S) (B : QuantumPredicate σT D U)
    (C : QuantumPredicate σT D T) {P : Prog σT D} (φ ψ η : σT → Prop)
    (h : ParDerivable (A.toSource φ) P (B.toSource ψ))
    (hη : P.PreservesParameters η)
    (hp : P.PreservesParameters C.frameData) (hq : P.AvoidsRegister T)
    (hpost : ∀ s, Disjoint (U s) (T s)) :
    ParDerivable ((A.tensor C).toSource (fun s => φ s ∧ η s)) P
      ((B.tensor C).toSource (fun s => ψ s ∧ η s)) := by
  have hc := (h.frameClassicalStrict η hη).frameClassicalStrict
    C.Defined (hp.comp FrameData.defined)
  let K : σT → EndM D univ := fun s => (C.frameData s).liftedFactor
  have hf : P.KrausFrame K :=
    P.krausFrame_of_parameters C.frameData FrameData.signature
      (fun c => c.factor) hp hq
  refine hc.filterSource K (fun s => (C.frameData s).liftedFactor_contractive) hf
    _ _ ?_ ?_ ?_ ?_
  · intro s hs
    exact ⟨⟨hs.1, hs.2.2.1⟩, hs.2.1⟩
  · intro s hs
    exact ⟨hs.1.1, hs.2, hs.1.2, hpost s⟩
  · intro s hs
    exact A.tensor_op_factor C φ η s hs.2
  · intro s hs
    exact B.tensor_op_factor C ψ η s ⟨hs.2, hs.1.2, hpost s⟩

end ParDerivable

end Qhl

#print axioms Qhl.TotDerivable.quantumFrame
#print axioms Qhl.ParDerivable.quantumFrame
