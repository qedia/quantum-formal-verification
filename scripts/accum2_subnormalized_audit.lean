import Qhl.Logic.Source.TensorFrame
import Qhl.Logic.Source.RulesSoundness
import Qhl.Logic.Source.AccumulationDomainTest

/-! Focused checks for restored subnormalized Accum2 and its Frame corollary.
The empty-family test exercises a genuinely subnormalized case on a diverging
program; it does not assume a termination proof or use scalar Convex2. -/
open Qhl Finset
open scoped ComplexOrder

namespace Qhl.Accum2SubnormalizedAudit
variable {L : Type*} [Fintype L] [DecidableEq L]
  {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Inhabited (D i)] {σT : Type*}

theorem zero_deriv (P : Prog σT D) (φ ψ : σT → Prop) :
    TotDerivable (CQAssertion.ofAssn Assn.zero φ) P
      (CQAssertion.ofAssn Assn.zero ψ) := by
  let E : Empty → CQAssertion σT D := Empty.elim
  let K : σT → Empty → EndM D univ := fun _ => Empty.elim
  have hK : ∀ s, ∑ i, LinearMap.adjoint (K s i) ∘ₗ K s i ≤ 1 := by
    intro s
    simpa using (isEffect_one (E := HS D univ)).1
  have h := TotDerivable.accum2Sub φ ψ E E K hK P
    (fun i => Empty.elim i) (fun _ _ i => Empty.elim i) (fun i => Empty.elim i)
  refine .conseqDomain ?_ h ?_
  · constructor
    · intro s hs
      exact ⟨hs.1, fun i => Empty.elim i⟩
    · intro s _
      simp [CQAssertion.ofAssn, CQAssertion.krausSubnormalized, Assn.zero]
  · constructor
    · intro s hs
      exact ⟨hs.1, trivial⟩
    · intro s _
      simp [CQAssertion.ofAssn, CQAssertion.krausSubnormalized, Assn.zero]

-- A zero-effect total triple has no termination claim on a positive input effect.
example : TotDerivable
    (CQAssertion.ofAssn (Assn.zero : Assn σT D) (fun _ => True))
    (.while (fun _ => true) .skip)
    (CQAssertion.ofAssn Assn.zero (fun _ => True)) :=
  zero_deriv _ _ _

-- The strengthened all-child post-definedness is unchanged by subnormalization.
example {ι : Type} [Fintype ι] (φ ψ : σT → Prop)
    (A B : ι → CQAssertion σT D)
    (K : σT → ι → EndM D univ)
    (hK : ∀ s, ∑ i, LinearMap.adjoint (K s i) ∘ₗ K s i ≤ 1)
    (P : Prog σT D) (hf : ∀ i, P.KrausFrame (fun s => K s i))
    (hd : ∀ s, ψ s → ∀ i, (B i).defined s)
    (h : ∀ i, ParDerivable ((A i).withClassical φ) P ((B i).withClassical ψ)) :
    validPar (CQAssertion.krausSubnormalized φ A K hK).toAssn P
      (CQAssertion.krausSubnormalized ψ B K hK).toAssn :=
  (ParDerivable.accum2 φ ψ A B K hK P hf hd h).sound

#print axioms zero_deriv
#print axioms Qhl.sum_NTH_krausMap_le
#print axioms Qhl.CQAssertion.validTot_kraus
#print axioms Qhl.CQAssertion.validPar_krausSubnormalized
#print axioms Qhl.TotDerivable.tensorFrame
#print axioms Qhl.ParDerivable.sound
#print axioms Qhl.TotDerivable.sound
end Qhl.Accum2SubnormalizedAudit
