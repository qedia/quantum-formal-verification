import Qhl.Logic.Source.Rules

/-! # Semantic soundness of source derivations -/

namespace Qhl

variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)] {σT : Type*}

namespace CQAssertion

/-- Source initialization agrees with the semantic initialization precondition. -/
theorem initPreSource_toAssn (A : CQAssertion σT D) (S : σT → Finset L) :
    (A.initPreSource S).toAssn = A.toAssn.initPre S := by
  apply Assn.ext
  funext σ
  by_cases h : A.classical σ ∧ A.defined σ
  · change ((A.quantum.initPre S).mask
        (fun τ => A.classical τ ∧ A.defined τ)).op σ =
        ((A.quantum.mask (fun τ => A.classical τ ∧ A.defined τ)).initPre S).op σ
    simp only [Assn.initPre_op,
      Assn.mask_op_of_pos (φ := fun τ => A.classical τ ∧ A.defined τ) h]
  · change ((A.quantum.initPre S).mask
        (fun τ => A.classical τ ∧ A.defined τ)).op σ =
        ((A.quantum.mask (fun τ => A.classical τ ∧ A.defined τ)).initPre S).op σ
    simp only [Assn.initPre_op,
      Assn.mask_op_of_neg (φ := fun τ => A.classical τ ∧ A.defined τ) h,
      map_zero]

/-- Source unitary agrees with the semantic unitary precondition. -/
theorem unitaryPreSource_toAssn (A : CQAssertion σT D) {k : ℕ}
    (r : RegExpr σT L k) (U : ∀ σ, UnitaryOp (TSpace D (r σ))) :
    (A.unitaryPreSource r U).toAssn = A.toAssn.unitaryPre r U := by
  apply Assn.ext
  funext σ
  by_cases hc : A.classical σ
  · by_cases hd : A.defined σ
    · by_cases hi : Function.Injective (r σ)
      · simp [toAssn, unitaryPreSource, Assn.unitaryPre, Assn.mask, hc, hd, hi]
      · simp [toAssn, unitaryPreSource, Assn.unitaryPre, Assn.mask, hc, hd, hi]
    · simp [toAssn, unitaryPreSource, Assn.unitaryPre, Assn.mask, hc, hd]
  · simp [toAssn, unitaryPreSource, Assn.unitaryPre, Assn.mask, hc]

/-- Source conditionals agree with the semantic guard. -/
theorem cond_toAssn (A : CQAssertion σT D) (b : σT → Bool) :
    Assn.guard b
      (A.withClassical fun σ => A.classical σ ∧ b σ = true).toAssn
      (A.withClassical fun σ => A.classical σ ∧ b σ = false).toAssn =
      A.toAssn := by
  classical
  apply Assn.ext
  funext σ
  cases hb : b σ
  · rw [Assn.guard_op_of_false hb]
    simp only [toAssn, withClassical, Assn.mask]
    simp [hb]
  · rw [Assn.guard_op_of_true hb]
    simp only [toAssn, withClassical, Assn.mask]
    simp [hb]

/-- The all-outcome source precondition lies below the semantic measurement
transformer while retaining every operand's definedness. -/
private theorem measureAll_valid (A : CQAssertion σT D) {m k : Nat}
    (r : RegExpr σT L k) (M : ∀ s, QMeasure m (TSpace D (r s)))
    (x : SourceVariable σT (Fin m)) :
    validTot (A.measureAllPreSource r M x.set).toAssn
      (.measure m k r M x.set) A.toAssn :=
  validTot_conseq (A.measureAllPreSource_le r M x.set)
    (validTot_measure r M x.set A.toAssn) (Assn.le_refl' _)

end CQAssertion

/-- Every source partial derivation is semantically valid. -/
theorem ParDerivable.sound {A B : CQAssertion σT D} {P : Prog σT D}
    (h : ParDerivable A P B) : validPar A.toAssn P B.toAssn := by
  induction h with
  | skip A => exact (validTot_skip A.toAssn).validPar
  | assign f A =>
      rw [CQAssertion.toAssn_subst]
      exact (validTot_assign f A.toAssn).validPar
  | initProg S A =>
      rw [CQAssertion.initPreSource_toAssn]
      exact (validTot_init S A.toAssn).validPar
  | unitary r U A =>
      rw [CQAssertion.unitaryPreSource_toAssn]
      exact (validTot_unitary r U A.toAssn).validPar
  | measureAll r M x A => exact (CQAssertion.measureAll_valid A r M x).validPar
  | mask b h ih =>
      rw [CQAssertion.quantumMask_toAssn] at ih
      exact ih
  | seq h₁ h₂ ih₁ ih₂ => exact validPar_seq ih₁ ih₂
  | cond b h₁ h₀ ih₁ ih₀ =>
      rw [← CQAssertion.cond_toAssn]
      exact validPar_cond ih₁ ih₀
  | whileLoop b h ih =>
      rw [CQAssertion.guard_toAssn, CQAssertion.toAssn_eq_nested_mask] at ih
      rw [CQAssertion.toAssn_eq_nested_mask, CQAssertion.exit_toAssn]
      exact validPar_while ih
  | conseqDomain hA h hB ih =>
      exact validPar_conseq (CQAssertion.domainEntails_toAssn_le hA) ih
        (CQAssertion.domainEntails_toAssn_le hB)
  | accum2 φ ψ A B K hK P hframe hdom hcomp ih =>
      exact CQAssertion.validPar_krausSubnormalized φ ψ A B K hK P hframe
        (fun σ hψ i j => ⟨fun _ => hdom σ hψ j, fun _ => hdom σ hψ i⟩) ih
  | accum1 φ ψ A B K J hK hJ P hframe hexcl hdom hcomp ih =>
      exact CQAssertion.validPar_accumOne φ ψ A B K J hK hJ P
        hframe hexcl hdom ih

/-- Every source total derivation is semantically valid. -/
theorem TotDerivable.sound {A B : CQAssertion σT D} {P : Prog σT D}
    (h : TotDerivable A P B) : validTot A.toAssn P B.toAssn := by
  induction h with
  | skip A => exact validTot_skip A.toAssn
  | assign f A =>
      rw [CQAssertion.toAssn_subst]
      exact validTot_assign f A.toAssn
  | initProg S A =>
      rw [CQAssertion.initPreSource_toAssn]
      exact validTot_init S A.toAssn
  | unitary r U A =>
      rw [CQAssertion.unitaryPreSource_toAssn]
      exact validTot_unitary r U A.toAssn
  | measureAll r M x A => exact (CQAssertion.measureAll_valid A r M x)
  | mask b h ih =>
      rw [CQAssertion.quantumMask_toAssn] at ih
      exact ih
  | seq h₁ h₂ ih₁ ih₂ => exact validTot_seq ih₁ ih₂
  | cond b h₁ h₀ ih₁ ih₀ =>
      rw [← CQAssertion.cond_toAssn]
      exact validTot_cond ih₁ ih₀
  | whileLoop b t hbound hBody ihBody =>
      exact validTot_sourceWhileMerged_ghost t hbound ihBody
  | conseqDomain hA h hB ih =>
      exact validTot_conseq (CQAssertion.domainEntails_toAssn_le hA) ih
        (CQAssertion.domainEntails_toAssn_le hB)
  | accum2Sub φ ψ A B K hK P hframe hdom hcomp ih =>
      exact CQAssertion.validTot_kraus φ ψ A B K hK P hframe
        (fun σ hψ i j => ⟨fun _ => hdom σ hψ j, fun _ => hdom σ hψ i⟩) ih
  | accum1 φ ψ A B K J hK hJ P hframe hexcl hdom hcomp ih =>
      exact CQAssertion.validTot_accumOne φ ψ A B K J (fun s => (hK s).le) hJ P
        hframe hexcl hdom ih


#print axioms ParDerivable.sound
#print axioms TotDerivable.sound

end Qhl
