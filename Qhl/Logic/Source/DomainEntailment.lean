import Qhl.Logic.Source.TotalLoop

/-! # Domain-aware cq entailment

The common source Consequence rule compares states satisfying both the source
classical condition and quantum-predicate domain. This relation preserves their
interpretation as masked effects. Strict `CQAssertion.Entails` remains a
sufficient interface. Strict Mask and all-operand definedness in measurement
and accumulation are separate rule premises.
-/

namespace Qhl

variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable {σT : Type*}

namespace CQAssertion

/-- Cq entailment used by the common source Consequence rule: active source
states satisfy the target condition and domain, and their quantum effects are ordered. -/
def DomainEntails (A B : CQAssertion σT D) : Prop :=
  (∀ σ, A.classical σ ∧ A.defined σ → B.classical σ ∧ B.defined σ) ∧
    (∀ σ, A.classical σ ∧ A.defined σ → A.quantum.op σ ≤ B.quantum.op σ)

theorem domainEntails_refl (A : CQAssertion σT D) : DomainEntails A A :=
  ⟨fun _ h => h, fun _ _ => le_rfl⟩

theorem domainEntails_trans {A B C : CQAssertion σT D}
    (hAB : DomainEntails A B) (hBC : DomainEntails B C) : DomainEntails A C := by
  constructor
  · intro σ hA
    exact hBC.1 σ (hAB.1 σ hA)
  · intro σ hA
    exact (hAB.2 σ hA).trans (hBC.2 σ (hAB.1 σ hA))

/-- Strict source entailment is a sufficient instance of domain-aware entailment. -/
theorem domainEntails_of_entails {A B : CQAssertion σT D}
    (h : Entails A B) : DomainEntails A B := by
  constructor
  · intro σ hA
    exact ⟨h.1 σ hA.1, (h.2 σ hA.1).1.mp hA.2⟩
  · intro σ hA
    exact (h.2 σ hA.1).2 hA.2

/-- Domain-aware entailment implies semantic consequence. A defined zero source
still has an active classical condition, so semantic order need not imply entailment. -/
theorem domainEntails_toAssn_le [∀ i, Inhabited (D i)] {A B : CQAssertion σT D}
    (h : DomainEntails A B) : A.toAssn ≤ B.toAssn := by
  apply Assn.mask_le_mask
  · exact h.1
  · exact h.2

theorem domainEntails_subst {A B : CQAssertion σT D} (f : σT → σT)
    (h : DomainEntails A B) : DomainEntails (A.subst f) (B.subst f) := by
  constructor
  · intro σ hσ
    exact h.1 (f σ) hσ
  · intro σ hσ
    exact h.2 (f σ) hσ

/-- Adding the same classical condition preserves domain-aware entailment. -/
theorem domainEntails_frameClassical {A B : CQAssertion σT D}
    (h : DomainEntails A B) (η : σT → Prop) :
    DomainEntails (A.withClassical fun σ => A.classical σ ∧ η σ)
      (B.withClassical fun σ => B.classical σ ∧ η σ) := by
  constructor
  · intro σ hA
    have hB := h.1 σ ⟨hA.1.1, hA.2⟩
    exact ⟨⟨hB.1, hA.1.2⟩, hB.2⟩
  · intro σ hA
    exact h.2 σ ⟨hA.1.1, hA.2⟩

/-- Domain-aware entailment is strict entailment after conjoining each quantum
predicate's domain to its own classical condition. -/
theorem domainEntails_iff_entails_guarded (A B : CQAssertion σT D) :
    DomainEntails A B ↔
      Entails (A.withClassical fun σ => A.classical σ ∧ A.defined σ)
        (B.withClassical fun σ => B.classical σ ∧ B.defined σ) := by
  constructor
  · intro h
    constructor
    · exact h.1
    · intro σ hA
      have hB := h.1 σ hA
      exact ⟨⟨fun _ => hB.2, fun _ => hA.2⟩, fun _ => h.2 σ hA⟩
  · intro h
    constructor
    · exact h.1
    · intro σ hA
      exact (h.2 σ hA).2 hA.2

/-- Mutual domain-aware entailment identifies active states and their effects. -/
theorem domainEntails_mutual_iff (A B : CQAssertion σT D) :
    (DomainEntails A B ∧ DomainEntails B A) ↔
      (∀ σ, (A.classical σ ∧ A.defined σ) ↔ (B.classical σ ∧ B.defined σ)) ∧
        (∀ σ, A.classical σ ∧ A.defined σ → A.quantum.op σ = B.quantum.op σ) := by
  constructor
  · rintro ⟨hAB, hBA⟩
    constructor
    · intro σ
      exact ⟨hAB.1 σ, hBA.1 σ⟩
    · intro σ hA
      exact le_antisymm (hAB.2 σ hA) (hBA.2 σ (hAB.1 σ hA))
  · rintro ⟨hc, hq⟩
    constructor
    · exact ⟨fun σ hA => (hc σ).mp hA, fun σ hA => (hq σ hA).le⟩
    · exact ⟨fun σ hB => (hc σ).mpr hB, fun σ hB => (hq σ ((hc σ).mpr hB)).ge⟩

/-- A partially defined predicate entails the total identity under the same
classical condition. Strict entailment additionally requires totality there. -/
theorem domainEntails_identity (A : CQAssertion σT D) :
    DomainEntails A (identity A.classical) := by
  constructor
  · intro σ hA
    exact ⟨hA.1, trivial⟩
  · intro σ _
    exact (A.quantum.isEffect σ).2

/-- A false target condition blocks domain-aware entailment at any active
source state, including one with a zero quantum effect. -/
theorem not_domainEntails_of_active_false {A B : CQAssertion σT D}
    (σ : σT) (hA : A.classical σ ∧ A.defined σ) (hB : ¬ B.classical σ) :
    ¬ DomainEntails A B := by
  intro h
  exact hB (h.1 σ hA).1

end CQAssertion

end Qhl
