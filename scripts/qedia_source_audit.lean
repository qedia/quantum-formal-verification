import Qhl.Logic.Source.TensorFrame

/-! Focused controls for QEDIA entailment and partial predicates. -/
namespace Qhl.SourceAudit

abbrev D (_ : Fin 1) := Fin 2

def partialA : CQAssertion Bool D where
  classical _ := True
  defined b := b = true
  quantum := Assn.one

def totalA : CQAssertion Bool D :=
  CQAssertion.ofAssn Assn.one (fun _ => True)

/-- Exposing post-WD does not assume it from the original classical formula. -/
theorem exposed : TotDerivable partialA .skip
    (partialA.withClassical fun b => True ∧ b = true) :=
  (TotDerivable.skip partialA).postDefined

theorem preserved : TotDerivable
    (partialA.withClassical fun b => True ∧ b = true) .skip
    (partialA.withClassical fun b => True ∧ b = true) :=
  (TotDerivable.skip partialA).frameClassicalStrict (fun b => b = true) trivial

theorem no_unconditional_domain :
    ¬ (∀ b, partialA.classical b → partialA.defined b) := by
  intro h
  have hf : false = true := h false trivial
  cases hf

/-- Definedness outside the source's active domain is not required. -/
theorem domain_entailment : CQAssertion.DomainEntails partialA totalA :=
  ⟨fun _ _ => ⟨trivial, trivial⟩, fun _ _ => le_rfl⟩

/-- The target must still be defined on every active source state. -/
theorem no_reverse_domain_entailment :
    ¬ CQAssertion.DomainEntails totalA partialA := by
  intro h
  have hf : false = true := (h.1 false ⟨trivial, trivial⟩).2
  cases hf

theorem consequence : TotDerivable partialA .skip totalA :=
  .conseqDomain domain_entailment (.skip totalA)
    (CQAssertion.domainEntails_refl _)

theorem consequence_sound : validTot partialA.toAssn (.skip : Prog Bool D)
    totalA.toAssn := consequence.sound

end Qhl.SourceAudit

#print axioms Qhl.SourceAudit.exposed
#print axioms Qhl.SourceAudit.preserved
#print axioms Qhl.SourceAudit.no_unconditional_domain
#print axioms Qhl.SourceAudit.domain_entailment
#print axioms Qhl.SourceAudit.no_reverse_domain_entailment
#print axioms Qhl.SourceAudit.consequence_sound
#print axioms Qhl.ParDerivable.quantumFrame
#print axioms Qhl.TotDerivable.quantumFrame
