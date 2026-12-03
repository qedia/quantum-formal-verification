import Qhl.Logic.Source.ClassicalInvariance
import Qhl.Program.PreservesParameters

/-! # Preserved classical conditions in source contracts

Classical Invariance is derived from strict Consequence, Mask, and singleton
Accum2. Both the general partial-predicate interface and its total-predicate
specialization preserve their existing statements. Domain-restriction helpers
below use the common active-domain Consequence rule.
-/
namespace Qhl
open Finset
open scoped NNReal
variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)] {σT : Type*}

/-- Frame a structurally preserved classical condition through a source derivation.
The source assertions may be partially defined: their domains are unchanged,
including every operand domain in measurement and accumulation rules. -/
theorem TotDerivable.frameClassicalSource {A B : CQAssertion σT D}
    {P : Prog σT D} (h : TotDerivable A P B) :
    ∀ (θ : σT → Prop), P.PreservesParameters θ →
      TotDerivable (A.withClassical fun σ => A.classical σ ∧ θ σ) P
        (B.withClassical fun σ => B.classical σ ∧ θ σ) :=
  fun θ hp => h.frameClassicalStrict θ hp

/-- Carry a preserved additional register domain through both endpoints. -/
theorem TotDerivable.restrictDomain {A B : CQAssertion σT D} {P : Prog σT D}
    (h : TotDerivable A P B) (d : σT → Prop) (hd : P.PreservesParameters d) :
    TotDerivable (A.onDomain d) P (B.onDomain d) := by
  refine .conseqDomain ?_ (h.frameClassicalSource d hd) ?_
  · exact ⟨fun _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩, fun _ _ => le_rfl⟩
  · exact ⟨fun _ h => ⟨h.1.1,h.1.2,h.2⟩, fun _ _ => le_rfl⟩

theorem TotDerivable.accum2Domain {ι : Type} [Fintype ι] (φ ψ : σT → Prop)
      (A B : ι → CQAssertion σT D)
      (K : σT → ι → EndM D (Finset.univ : Finset L))
      (hK : ∀ σ, ∑ i, LinearMap.adjoint (K σ i) ∘ₗ K σ i = 1)
      (P : Prog σT D) (hframe : ∀ i, P.KrausFrame (fun σ => K σ i))
      (d : σT → Prop) (hd : P.PreservesParameters d)
      (hdom : ∀ σ, ψ σ → ∀ i, (B i).defined σ)
    (h : ∀ i, TotDerivable ((A i).withClassical φ) P ((B i).withClassical ψ)) :
      TotDerivable ((CQAssertion.kraus φ A K hK).onDomain d) P
        ((CQAssertion.kraus ψ B K hK).onDomain d) :=
  (TotDerivable.accum2 φ ψ A B K hK P hframe hdom h).restrictDomain d hd

theorem TotDerivable.accum1Domain {ι : Type} [Fintype ι] (φ : σT → Prop) (ψ : ι → σT → Prop)
      (A : ι → CQAssertion σT D) (B : CQAssertion σT D)
      (K : σT → ι → EndM D (Finset.univ : Finset L))
      (J : σT → EndM D (Finset.univ : Finset L))
      (hK : ∀ σ, ∑ i, LinearMap.adjoint (K σ i) ∘ₗ K σ i = 1)
      (hJ : ∀ σ, LinearMap.adjoint (J σ) ∘ₗ J σ ≤ 1)
      (P : Prog σT D) (hframe : ∀ i, P.KrausFrame (fun σ => K σ i))
      (d : σT → Prop) (hd : P.PreservesParameters d)
      (hexcl : ∀ σ i j, i ≠ j → ψ i σ → ¬ ψ j σ)
      (hdom : ∀ σ i (ρ : PDensity D), (ρ.conj (K σ i)).op ≤ (ρ.conj (J σ)).op)
    (h : ∀ i, TotDerivable ((A i).withClassical φ) P (B.withClassical (ψ i))) :
      TotDerivable ((CQAssertion.kraus φ A K hK).onDomain d) P
        ((CQAssertion.krausOne (fun σ => ∃ i, ψ i σ) B J hJ).onDomain d) :=
  (TotDerivable.accum1 φ ψ A B K J hK hJ P hframe hexcl hdom h).restrictDomain d hd

/-- Frame a syntactically preserved classical property without changing the
program or quantum endpoints. The total-predicate scope is explicit. -/
theorem TotDerivable.frameClassical {A B : Assn σT D} {P : Prog σT D}
    {φ ψ : σT → Prop}
    (h : TotDerivable (CQAssertion.ofAssn A φ) P (CQAssertion.ofAssn B ψ))
    (χ : σT → Prop) (hp : P.PreservesParameters χ) :
    TotDerivable (CQAssertion.ofAssn A (fun σ => φ σ ∧ χ σ)) P
      (CQAssertion.ofAssn B (fun σ => ψ σ ∧ χ σ)) :=
  h.frameClassicalStrict χ hp

/-- Frame a structurally preserved classical condition through a source derivation.
The source assertions may be partially defined: their domains are unchanged,
including every operand domain in measurement and accumulation rules. -/
theorem ParDerivable.frameClassicalSource {A B : CQAssertion σT D}
    {P : Prog σT D} (h : ParDerivable A P B) :
    ∀ (θ : σT → Prop), P.PreservesParameters θ →
      ParDerivable (A.withClassical fun σ => A.classical σ ∧ θ σ) P
        (B.withClassical fun σ => B.classical σ ∧ θ σ) :=
  fun θ hp => h.frameClassicalStrict θ hp

/-- Carry a preserved additional register domain through both endpoints. -/
theorem ParDerivable.restrictDomain {A B : CQAssertion σT D} {P : Prog σT D}
    (h : ParDerivable A P B) (d : σT → Prop) (hd : P.PreservesParameters d) :
    ParDerivable (A.onDomain d) P (B.onDomain d) := by
  refine .conseqDomain ?_ (h.frameClassicalSource d hd) ?_
  · exact ⟨fun _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩, fun _ _ => le_rfl⟩
  · exact ⟨fun _ h => ⟨h.1.1,h.1.2,h.2⟩, fun _ _ => le_rfl⟩

theorem ParDerivable.accum2Domain {ι : Type} [Fintype ι] (φ ψ : σT → Prop)
      (A B : ι → CQAssertion σT D)
      (K : σT → ι → EndM D (Finset.univ : Finset L))
      (hK : ∀ σ, ∑ i, LinearMap.adjoint (K σ i) ∘ₗ K σ i ≤ 1)
      (P : Prog σT D) (hframe : ∀ i, P.KrausFrame (fun σ => K σ i))
      (d : σT → Prop) (hd : P.PreservesParameters d)
      (hdom : ∀ σ, ψ σ → ∀ i, (B i).defined σ)
    (h : ∀ i, ParDerivable ((A i).withClassical φ) P ((B i).withClassical ψ)) :
      ParDerivable ((CQAssertion.krausSubnormalized φ A K hK).onDomain d) P
        ((CQAssertion.krausSubnormalized ψ B K hK).onDomain d) :=
  (ParDerivable.accum2 φ ψ A B K hK P hframe hdom h).restrictDomain d hd

theorem ParDerivable.accum1Domain {ι : Type} [Fintype ι] (φ : σT → Prop) (ψ : ι → σT → Prop)
      (A : ι → CQAssertion σT D) (B : CQAssertion σT D)
      (K : σT → ι → EndM D (Finset.univ : Finset L))
      (J : σT → EndM D (Finset.univ : Finset L))
      (hK : ∀ σ, ∑ i, LinearMap.adjoint (K σ i) ∘ₗ K σ i = 1)
      (hJ : ∀ σ, LinearMap.adjoint (J σ) ∘ₗ J σ ≤ 1)
      (P : Prog σT D) (hframe : ∀ i, P.KrausFrame (fun σ => K σ i))
      (d : σT → Prop) (hd : P.PreservesParameters d)
      (hexcl : ∀ σ i j, i ≠ j → ψ i σ → ¬ ψ j σ)
      (hdom : ∀ σ i (ρ : PDensity D), (ρ.conj (K σ i)).op ≤ (ρ.conj (J σ)).op)
    (h : ∀ i, ParDerivable ((A i).withClassical φ) P (B.withClassical (ψ i))) :
      ParDerivable ((CQAssertion.kraus φ A K hK).onDomain d) P
        ((CQAssertion.krausOne (fun σ => ∃ i, ψ i σ) B J hJ).onDomain d) :=
  (ParDerivable.accum1 φ ψ A B K J hK hJ P hframe hexcl hdom h).restrictDomain d hd

end Qhl
