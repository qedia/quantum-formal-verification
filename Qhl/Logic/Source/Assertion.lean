import Qhl.Logic.Assertion

/-! # Classical-quantum assertions with explicit definedness

The classical formula and quantum-predicate domain are retained separately
from their interpretation as a masked effect. `Entails` is the strict,
domain-equivalent sufficient relation. The common source Consequence rule uses
`DomainEntails`, defined in `Source.DomainEntailment`, to compare active states.
-/

namespace Qhl

variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)]
variable {σT : Type*}

/-- A source cq assertion retains the classical condition and the domain of its
quantum predicate formula. The effect outside that domain is semantically unused. -/
structure CQAssertion (σT : Type*) {L : Type*} [Fintype L] [DecidableEq L]
    (D : L → Type*) [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] where
  /-- Interpretation of the classical formula. -/
  classical : σT → Prop
  /-- States where the quantum predicate formula is well-defined. -/
  defined : σT → Prop
  /-- The quantum effect, relevant only where `defined` holds. -/
  quantum : Assn σT D

namespace CQAssertion

/-- Quantum entailment with equivalent domains under a classical condition. -/
def QuantumEntails (φ : σT → Prop) (A B : CQAssertion σT D) : Prop :=
  ∀ σ, φ σ → (A.defined σ ↔ B.defined σ) ∧
    (A.defined σ → A.quantum.op σ ≤ B.quantum.op σ)

/-- Strict cq entailment requires classical implication and equivalent quantum
domains under the source classical condition. It implies the domain-aware
entailment used by the common source Consequence rule. -/
def Entails (A B : CQAssertion σT D) : Prop :=
  (∀ σ, A.classical σ → B.classical σ) ∧ QuantumEntails A.classical A B

/-- Strict source entailment is reflexive. -/
theorem entails_refl (A : CQAssertion σT D) : Entails A A := by
  constructor
  · intro σ h
    exact h
  · intro σ _
    exact ⟨Iff.rfl, fun _ => le_rfl⟩

/-- Strict source entailment is transitive, including domain equivalence. -/
theorem entails_trans {A B C : CQAssertion σT D}
    (hAB : Entails A B) (hBC : Entails B C) : Entails A C := by
  constructor
  · intro σ hA
    exact hBC.1 σ (hAB.1 σ hA)
  · intro σ hA
    obtain ⟨hABd, hABq⟩ := hAB.2 σ hA
    obtain ⟨hBCd, hBCq⟩ := hBC.2 σ (hAB.1 σ hA)
    exact ⟨hABd.trans hBCd, fun hd => (hABq hd).trans (hBCq (hABd.mp hd))⟩

/-- Interpret a source assertion as an assertion for the existing semantic
rules, masking states failing either the classical formula or definedness. -/
noncomputable def toAssn (A : CQAssertion σT D) : Assn σT D :=
  A.quantum.mask fun σ => A.classical σ ∧ A.defined σ

theorem toAssn_op_of_pos (A : CQAssertion σT D) (s : σT)
    (h : A.classical s ∧ A.defined s) : A.toAssn.op s = A.quantum.op s :=
  Assn.mask_op_of_pos h

theorem toAssn_op_of_neg (A : CQAssertion σT D) (s : σT)
    (h : ¬ (A.classical s ∧ A.defined s)) : A.toAssn.op s = 0 :=
  Assn.mask_op_of_neg h

/-- Strict source entailment implies order of the interpreted assertions. -/
theorem entails_toAssn_le {A B : CQAssertion σT D}
    (h : Entails A B) : A.toAssn ≤ B.toAssn := by
  apply Assn.mask_le_mask
  · intro σ hσ
    exact ⟨h.1 σ hσ.1, (h.2 σ hσ.1).1.mp hσ.2⟩
  · intro σ hσ
    exact (h.2 σ hσ.1).2 hσ.2

/-- Substitute a classical-state transformation into all three components. -/
def subst (A : CQAssertion σT D) (f : σT → σT) : CQAssertion σT D where
  classical σ := A.classical (f σ)
  defined σ := A.defined (f σ)
  quantum := A.quantum.comp f

theorem subst_comp (A : CQAssertion σT D) (f g : σT → σT) :
    (A.subst f).subst g = A.subst (f ∘ g) := rfl

/-- Substitution preserves strict source entailment. -/
theorem entails_subst {A B : CQAssertion σT D} (f : σT → σT)
    (h : Entails A B) : Entails (A.subst f) (B.subst f) := by
  constructor
  · intro σ hσ
    exact h.1 (f σ) hσ
  · intro σ hσ
    exact h.2 (f σ) hσ

/-- Interpretation commutes with substitution of classical states. -/
theorem toAssn_subst (A : CQAssertion σT D) (f : σT → σT) :
    (A.subst f).toAssn = A.toAssn.comp f := by
  apply Assn.ext
  funext σ
  rfl

/-- Strict source equivalence is mutual strict entailment. -/
def Eqv (A B : CQAssertion σT D) : Prop := Entails A B ∧ Entails B A

/-- Strict source equivalence identifies classical conditions, domains under
those conditions, and the active quantum effects. -/
theorem eqv_iff (A B : CQAssertion σT D) : Eqv A B ↔
    (∀ σ, A.classical σ ↔ B.classical σ) ∧
      (∀ σ, A.classical σ → (A.defined σ ↔ B.defined σ) ∧
        (A.defined σ → A.quantum.op σ = B.quantum.op σ)) := by
  constructor
  · rintro ⟨hAB, hBA⟩
    constructor
    · intro σ
      exact ⟨hAB.1 σ, hBA.1 σ⟩
    · intro σ hA
      obtain ⟨hd, hle⟩ := hAB.2 σ hA
      obtain ⟨_, hge⟩ := hBA.2 σ (hAB.1 σ hA)
      exact ⟨hd, fun hdef => le_antisymm (hle hdef) (hge (hd.mp hdef))⟩
  · rintro ⟨hc, hq⟩
    constructor
    · constructor
      · intro σ hA
        exact (hc σ).mp hA
      · intro σ hA
        obtain ⟨hd, heq⟩ := hq σ hA
        exact ⟨hd, fun hdef => (heq hdef).le⟩
    · constructor
      · intro σ hB
        exact (hc σ).mpr hB
      · intro σ hB
        obtain ⟨hd, heq⟩ := hq σ ((hc σ).mpr hB)
        exact ⟨hd.symm, fun hdef => (heq (hd.mpr hdef)).ge⟩

end CQAssertion

end Qhl
