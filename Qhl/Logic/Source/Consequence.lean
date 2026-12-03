import Qhl.Logic.Source.Assertion
import Qhl.Logic.Soundness

/-! # Source consequence as an interface to the existing derivations -/

namespace Qhl

variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)]
variable {σT : Type*}

/-- Source consequence preserves semantic partial correctness. -/
theorem validPar_sourceConseq {A A' B' B : CQAssertion σT D} {P : Prog σT D}
    (hA : CQAssertion.Entails A A')
    (h : validPar A'.toAssn P B'.toAssn)
    (hB : CQAssertion.Entails B' B) : validPar A.toAssn P B.toAssn :=
  validPar_conseq (CQAssertion.entails_toAssn_le hA) h
    (CQAssertion.entails_toAssn_le hB)

/-- Source consequence preserves semantic total correctness. -/
theorem validTot_sourceConseq {A A' B' B : CQAssertion σT D} {P : Prog σT D}
    (hA : CQAssertion.Entails A A')
    (h : validTot A'.toAssn P B'.toAssn)
    (hB : CQAssertion.Entails B' B) : validTot A.toAssn P B.toAssn :=
  validTot_conseq (CQAssertion.entails_toAssn_le hA) h
    (CQAssertion.entails_toAssn_le hB)

/-- Masked inequality cannot recover source entailment: zero effects conceal
a failed classical implication, even when both predicates are defined. -/
theorem masked_le_not_source_entails_classical :
    ∃ A B : CQAssertion Unit D,
      A.toAssn ≤ B.toAssn ∧ ¬ CQAssertion.Entails A B := by
  let A : CQAssertion Unit D :=
    ⟨fun _ => True, fun _ => True, Assn.zero⟩
  let B : CQAssertion Unit D :=
    ⟨fun _ => False, fun _ => True, Assn.zero⟩
  refine ⟨A, B, ?_, ?_⟩
  · intro σ
    simp [CQAssertion.toAssn, A, B]
  · intro h
    exact (h.1 () trivial).elim

/-- A zero effect also conceals disagreement about definedness under an
identical, everywhere-true classical condition. -/
theorem masked_le_not_source_entails_defined :
    ∃ A B : CQAssertion Unit D,
      A.toAssn ≤ B.toAssn ∧ ¬ CQAssertion.Entails A B := by
  let A : CQAssertion Unit D :=
    ⟨fun _ => True, fun _ => True, Assn.zero⟩
  let B : CQAssertion Unit D :=
    ⟨fun _ => True, fun _ => False, Assn.zero⟩
  refine ⟨A, B, ?_, ?_⟩
  · intro σ
    simp [CQAssertion.toAssn, A, B]
  · intro h
    exact (h.2 () trivial).1.mp trivial

end Qhl
