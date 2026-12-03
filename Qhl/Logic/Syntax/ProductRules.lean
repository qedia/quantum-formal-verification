import Qhl.Logic.Syntax.CoherentProductState
import Qhl.Logic.Syntax.Counted
import Qhl.Logic.Syntax.ProductStateBridge

/-! Local gates and counted loops at explicit product-formula interfaces. -/
namespace Qhl.Syntax
open Finset
variable {L : Type*} [Fintype L] [DecidableEq L]
  {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Inhabited (D i)] {σT : Type*}

/-- Backward gate reasoning preserves every product factor's domain.
The target factor norms are genuine mathematical premises, not consequences
of normalization of the whole tensor. -/
theorem productUnitaryPre {k : ℕ} (rE : RegExpr σT L k)
    (gE : ∀ s, UnitaryOp (TSpace D (rE s)))
    (v w : σT → ∀ i, EuclideanSpace ℂ (D i))
    (hw : ∀ s i, ‖w s i‖ = 1) (φ ψ : σT → Prop)
    (hc : ∀ s, φ s → ψ s)
    (hact : ∀ s, φ s → ∃ hinj : Function.Injective (rE s),
      regLift ⟨rE s, hinj⟩ (gE s) (prodV D (W := univ) (v s)) =
        prodV D (W := univ) (w s)) :
    ((ambientProductFormula v).toSource φ).DomainEntails
      (((ambientProductFormula w).toSource ψ).unitaryPreSource rE gE) := by
  refine ⟨fun s h => ⟨hc s h.1, (hact s h.1).choose,
    defined_ambientProductFormula w hw s⟩, ?_⟩
  intro s h
  change ((ambientProductFormula v).toSource φ).quantum.op s ≤
    (((ambientProductFormula w).toSource ψ).quantum.unitaryPre rE gE).op s
  rw [QuantumPredicate.toSource_op_of_defined _ _ _ h.2,
    Assn.unitaryPre_op_of_dist _ _ _ (hact s h.1).choose,
    QuantumPredicate.toSource_op_of_defined _ _ _ (defined_ambientProductFormula w hw s)]
  simp only [QuantumPredicate.liftF_self, eval_ambientProductFormula]
  exact (adjoint_conj_outerLM_state ⟨rE s, (hact s h.1).choose⟩ (gE s)
    (hact s h.1).choose_spec).symm.le

theorem productUnitary {k : ℕ} (rE : RegExpr σT L k)
    (gE : ∀ s, UnitaryOp (TSpace D (rE s))) {φ : ClassicalFormula σT D}
    {v w : σT → ∀ i, EuclideanSpace ℂ (D i)}
    (hw : ∀ s i, ‖w s i‖ = 1)
    (hact : ∀ s, φ.eval s → ∃ hinj : Function.Injective (rE s),
      regLift ⟨rE s, hinj⟩ (gE s) (prodV D (W := univ) (v s)) = prodV D (W := univ) (w s)) :
    TotDerivable ((ambientProductFormula v).toSource φ.eval) (.unitary k rE gE)
      ((ambientProductFormula w).toSource φ.eval) := by
  exact .conseqDomain
    (productUnitaryPre rE gE v w hw φ.eval φ.eval (fun _ h => h) hact)
    (.unitary rE gE _) (CQAssertion.domainEntails_refl _)

theorem productLoop (c : CounterLens σT) (N : σT → ℕ) (φ : ClassicalFormula σT D)
    (hφ : ∀ s k, φ.eval (c.set s k) ↔ φ.eval s) (hN : ∀ s k, N (c.set s k) = N s)
    (fam : ℕ → σT → ∀ i, EuclideanSpace ℂ (D i))
    (hnorm : ∀ k s i, ‖fam k s i‖ = 1)
    (hins : ∀ k s v, fam k (c.set s v) = fam k s) (BODY : Prog σT D)
    (hbody : TotDerivable
      ((ambientProductFormula (fun s => fam (c.get s) s)).toSource (fun s => φ.eval s ∧ c.get s < N s))
      BODY ((ambientProductFormula (fun s => fam (c.get s + 1) s)).toSource
        (fun s => φ.eval s ∧ c.get s < N s)))
    (hrank : BODY.PreservesParameters (fun s => (↑(N s - c.get s) : Int))) :
    TotDerivable ((ambientProductFormula (fam 0)).toSource φ.eval) (countedProg c N BODY)
      ((ambientProductFormula (fun s => fam (N s) s)).toSource φ.eval) := by
  refine .conseqDomain (CQAssertion.domainEntails_refl _)
    (QuantumPredicate.countedClosedVar c N φ
      (fun k => ambientProductFormula (fun s => fam (k s) s))
      (fun k => defined_ambientProductFormula _ (fun s => hnorm (k s) s))
      (fun k s => by simp only [eval_ambientProductFormula])
      (fun k s v => by simp only [eval_ambientProductFormula, hins])
      BODY hφ hN hbody hrank) ?_
  exact QuantumPredicate.domainEntails_of_eval _ _ _ _
    (fun s h => ⟨h.1.1, h.2⟩) (fun _ _ => le_rfl)

/-- Single-cell action at a classical-state-indexed product family. -/
theorem productSingle (rE : RegExpr σT L 1)
    (gE : ∀ σ, UnitaryOp (TSpace D (rE σ))) {φ : ClassicalFormula σT D}
    (a : σT → L) (U : ∀ σ, UnitaryOp (EuclideanSpace ℂ (D (a σ))))
    {v w : σT → ∀ i, EuclideanSpace ℂ (D i)}
    (hw : ∀ σ i, ‖w σ i‖ = 1)
    (hlift : ∀ σ, φ.eval σ → ∃ hinj : Function.Injective (rE σ),
      regLift ⟨rE σ, hinj⟩ (gE σ)
        = regLift (D := D) (Reg.single (a σ)) (singleGate D (a σ) (U σ)))
    (hstep : ∀ σ, φ.eval σ → Function.update (v σ) (a σ)
        ((U σ : EuclideanSpace ℂ (D (a σ)) →ₗ[ℂ] EuclideanSpace ℂ (D (a σ)))
          (v σ (a σ))) = w σ) :
    TotDerivable
      ((ambientProductFormula v).toSource φ.eval) (.unitary 1 rE gE)
      ((ambientProductFormula w).toSource φ.eval) :=
  productUnitary rE gE hw fun σ hσ => by
    obtain ⟨hinj, hK⟩ := hlift σ hσ
    exact ⟨hinj, by rw [hK, regLift_singleGate_prodV, hstep σ hσ]⟩

/-- Two-cell action at a classical-state-indexed product family. -/
theorem productPair (rE : RegExpr σT L 2)
    (gE : ∀ σ, UnitaryOp (TSpace D (rE σ))) {φ : ClassicalFormula σT D}
    (a b : σT → L) (hab : ∀ σ, φ.eval σ → a σ ≠ b σ)
    (G : ∀ σ, UnitaryOp (EuclideanSpace ℂ (D (a σ) × D (b σ))))
    {v w : σT → ∀ i, EuclideanSpace ℂ (D i)}
    (hw : ∀ σ i, ‖w σ i‖ = 1)
    (hlift : ∀ σ (hσ : φ.eval σ), ∃ hinj : Function.Injective (rE σ),
      regLift ⟨rE σ, hinj⟩ (gE σ)
        = regLift (D := D) (Reg.pair (a σ) (b σ) (hab σ hσ))
            (pairGate (a σ) (b σ) (hab σ hσ) (G σ)))
    (hact : ∀ σ, φ.eval σ →
      ∃ (u' : EuclideanSpace ℂ (D (a σ))) (v' : EuclideanSpace ℂ (D (b σ))),
        (G σ : EuclideanSpace ℂ (D (a σ) × D (b σ)) →ₗ[ℂ]
          EuclideanSpace ℂ (D (a σ) × D (b σ))) (vpair (v σ (a σ)) (v σ (b σ))) = vpair u' v' ∧
        Function.update (Function.update (v σ) (a σ) u') (b σ) v' = w σ) :
    TotDerivable
      ((ambientProductFormula v).toSource φ.eval) (.unitary 2 rE gE)
      ((ambientProductFormula w).toSource φ.eval) :=
  productUnitary rE gE hw fun σ hσ => by
    obtain ⟨hinj, hK⟩ := hlift σ hσ
    obtain ⟨u', v', hG, hupd⟩ := hact σ hσ
    exact ⟨hinj, by
      rw [hK, regLift_pairGate_prodV (a σ) (b σ) (hab σ hσ) (G σ) (v σ) hG, hupd]⟩

/-- A local product identity changes an assertion cut without changing domains. -/
theorem productConsequence
    (f g : σT → ∀ i, EuclideanSpace ℂ (D i)) (hg : ∀ s i, ‖g s i‖ = 1)
    (φ ψ : σT → Prop) (hc : ∀ s, φ s → ψ s)
    (he : ∀ s, φ s → prodV D (W := univ) (f s) = prodV D (W := univ) (g s)) :
    ((ambientProductFormula f).toSource φ).DomainEntails
      ((ambientProductFormula g).toSource ψ) := by
  apply QuantumPredicate.domainEntails_of_eval
  · intro s h
    exact ⟨hc s h.1, defined_ambientProductFormula g hg s⟩
  · intro s h
    rw [eval_ambientProductFormula, eval_ambientProductFormula, he s h.1]

/-- Pure-state specification over arbitrary nonempty finite cell labels. -/
noncomputable abbrev vectorAssertion [Nonempty L]
    (v : σT → HS D univ) (φ : ClassicalFormula σT D) : AssertionFormula σT D :=
  ⟨φ, fun _ => univ, .state (FormalState.vector v)⟩

theorem vectorAssertion_source [Nonempty L]
    (v : σT → HS D univ) (hv : ∀ s, ‖v s‖ = 1) (φ : ClassicalFormula σT D) :
    (vectorAssertion v φ).toSource = CQAssertion.ofAssn (Assn.ofStateFam v hv) φ.eval :=
  QuantumPredicate.toSource_eq_of_eval _ (FormalState.defined_vector v hv) _
    (fun _ => by simp only [QuantumPredicate.eval, FormalState.eval_vector, Assn.ofStateFam_op]) _

/-- Pure-state specification with a mathematical vector and classical formula. -/
noncomputable abbrev stateAssertion (n : ℕ) [NeZero n]
    (v : σT → HS (QubitD n) univ) (φ : ClassicalFormula σT (QubitD n)) :
    AssertionFormula σT (QubitD n) :=
  ⟨φ, fun _ => univ, .state (FormalState.qubitVector n v)⟩

theorem stateAssertion_source (n : ℕ) [NeZero n]
    (v : σT → HS (QubitD n) univ) (hv : ∀ s, ‖v s‖ = 1)
    (φ : ClassicalFormula σT (QubitD n)) :
    (stateAssertion n v φ).toSource = CQAssertion.ofAssn (Assn.ofStateFam v hv) φ.eval :=
  QuantumPredicate.toSource_eq_of_eval _ (FormalState.defined_qubitVector n v hv) _
    (fun _ => by simp only [QuantumPredicate.eval, FormalState.eval_qubitVector, Assn.ofStateFam_op]) _

theorem stateConsequence (n : ℕ) [NeZero n]
    (v w : σT → HS (QubitD n) univ)
    (φ χ : ClassicalFormula σT (QubitD n))
    (hc : ∀ s, φ.eval s → χ.eval s) (he : ∀ s, φ.eval s → v s = w s) :
    (stateAssertion n v φ).toSource.DomainEntails (stateAssertion n w χ).toSource := by
  apply QuantumPredicate.state_domainEntails _ _ _ _ hc
  · exact fun s _ _ => FormalState.exists_qubitVector n w s
  · simpa only [FormalState.eval_qubitVector] using he

theorem stateUnitary (n : ℕ) [NeZero n] {k : ℕ} (r : RegExpr σT (Fin n) k)
    (U : ∀ s, UnitaryOp (TSpace (QubitD n) (r s)))
    (v w : σT → HS (QubitD n) univ)
    (φ : ClassicalFormula σT (QubitD n))
    (ha : ∀ s, φ.eval s → ∃ hi : Function.Injective (r s),
      regLift ⟨r s, hi⟩ (U s) (v s) = w s) :
    TotDerivable (stateAssertion n v φ).toSource (.unitary k r U)
      (stateAssertion n w φ).toSource := by
  apply QuantumPredicate.unitary_stateFormula (hB := FormalState.exists_productSum _ _ _)
    r U (FormalState.qubitVector n v)
    (FormalState.qubitVector n w)
    φ (fun s h => (ha s h).choose)
  intro s h
  simpa only [FormalState.eval_qubitVector] using (ha s h).choose_spec

/-- Count a closed vector family using the same family rule as product predicates. -/
theorem stateLoop (n : ℕ) [NeZero n] (c : CounterLens σT) (N : σT → ℕ)
    (φ : ClassicalFormula σT (QubitD n))
    (hφ : ∀ s k, φ.eval (c.set s k) ↔ φ.eval s) (hN : ∀ s k, N (c.set s k) = N s)
    (v : ℕ → σT → HS (QubitD n) univ) (hv : ∀ k s, ‖v k s‖ = 1)
    (hins : ∀ k s t, v k (c.set s t) = v k s) (BODY : Prog σT (QubitD n))
    (hbody : TotDerivable
      ((QuantumPredicate.state (FormalState.qubitVector n (fun s => v (c.get s) s))).toSource
        (fun s => φ.eval s ∧ c.get s < N s)) BODY
      ((QuantumPredicate.state (FormalState.qubitVector n (fun s => v (c.get s+1) s))).toSource
        (fun s => φ.eval s ∧ c.get s < N s)))
    (hrank : BODY.PreservesParameters (fun s => (↑(N s - c.get s) : Int))) :
    TotDerivable ((QuantumPredicate.state (FormalState.qubitVector n (v 0))).toSource φ.eval)
      (countedProg c N BODY)
      ((QuantumPredicate.state (FormalState.qubitVector n (fun s => v (N s) s))).toSource φ.eval) := by
  refine .conseqDomain (CQAssertion.domainEntails_refl _)
    (QuantumPredicate.countedClosedVar c N φ
      (fun k => .state (FormalState.qubitVector n (fun s => v (k s) s)))
      (fun k => FormalState.defined_qubitVector n _ (fun s => hv (k s) s))
      (fun _ _ => rfl)
      (fun k s t => by simp only [QuantumPredicate.eval, FormalState.eval_qubitVector, hins])
      BODY hφ hN hbody hrank) ?_
  exact QuantumPredicate.domainEntails_of_eval _ _ _ _
    (fun _ h => ⟨h.1.1, h.2⟩) (fun _ _ => le_rfl)

end Qhl.Syntax
