import Qhl.Logic.Syntax.ProductRules
import Qhl.Logic.Syntax.Counted
import Qhl.Logic.Syntax.CoherentProductState
import Qhl.Logic.ProductStateFam
import Qhl.Register.GraphState

/-! The literal Hadamard/CZ preparation program. Its closed product and signed
basis-sum invariants remain explicit formulas, and both loops use source rules. -/

namespace Qhl.ClusterStateTriple

open Finset

section

variable (n : ℕ) [NeZero n]

/-! ## §1. The registers and gates, as store-dependent expressions -/

/-- The one-cell register expression `q[cnt]` of the Hadamard layer. -/
def hReg : RegExpr ℕ (QubitL n) 1 := fun σ => (Reg.single (cell n σ)).toFun

/-- The Hadamard on the tuple space of the one-cell register. -/
noncomputable def hGate (σ : ℕ) : UnitaryOp (TSpace (QubitD n) (hReg n σ)) :=
  singleGate (QubitD n) (cell n σ) H

/-- The two-cell register expression `(q[cnt], q[cnt+1])` of an entangling
edge. -/
def czReg : RegExpr ℕ (QubitL n) 2 := fun σ => ![cell n σ, cell n (σ + 1)]

/-- The `CZ` on the tuple space of the edge's register; `1` where the register
expression degenerates (off the loop mask, `n = 1` only). -/
noncomputable def czGate (σ : ℕ) : UnitaryOp (TSpace (QubitD n) (czReg n σ)) :=
  if h : cell n σ ≠ cell n (σ + 1) then
    pairGate (cell n σ) (cell n (σ + 1)) h CZ
  else 1

/-! ## §2. The program: two counted `while` loops

Program constructors `.assign`, `.while`, `.seq`, `.unitary` only; the single
counter of the store `σT = ℕ` is re-initialised by each loop. -/

/-- **The Hadamard layer**: the counted loop
`cnt := 0 ; while cnt < n do q[cnt] *= H ; cnt := cnt + 1 od`. -/
noncomputable def hLayer : Prog ℕ (QubitD n) :=
  countedProg CounterLens.nat (fun _ => n) (.unitary 1 (hReg n) (hGate n))

/-- **The entangling layer**: the counted loop
`cnt := 0 ; while cnt < n−1 do (q[cnt], q[cnt+1]) *= CZ ; cnt := cnt + 1 od`
over the `n − 1` nearest-neighbour edges. -/
noncomputable def czChain : Prog ℕ (QubitD n) :=
  countedProg CounterLens.nat (fun _ => n - 1) (.unitary 2 (czReg n) (czGate n))

/-- **The program** (E-1): the Hadamard layer, then the `CZ` chain. -/
noncomputable def clusterProg : Prog ℕ (QubitD n) := (hLayer n).seq (czChain n)

end

/-! ## §6. Non-vacuity: both endpoints pinned -/

variable (n : ℕ)

/-- The precondition is literally the computational basis ket `∣0…0⟩`. -/
theorem preState_eq_deltav :
    allZerosOn (QubitL n) = deltav (QubitD n) fun _ => false :=
  allZerosOn_eq_deltav (QubitL n)

/-- The postcondition is literally the signed basis sum
`2^{-n/2} ∑_y (-1)^{∑_{j<n-1} y_j·y_{j+1}} ∣y⟩` — the 1D cluster state. -/
theorem clusterState_eq_sum :
    clusterVec n
      = ∑ m : Fin n → Bool,
          (((Real.sqrt 2 : ℂ))⁻¹ ^ n * czSign n (n - 1) m)
            • deltav (QubitD n) (fun i : ↥(univ : Finset (QubitL n)) => m (i : QubitL n)) :=
  clusterFam_eq_sum n (n - 1)

/-- The postcondition is a nonzero predicate: `∣C_n⟩ ≠ 0` (its `∣0…0⟩`
coordinate is `2^{-n/2}`, `clusterVec_apply_allFalse`). -/
theorem clusterState_ne_zero : clusterVec n ≠ 0 := clusterVec_ne_zero n

/-- **Stabilizer corollary**: the verified postcondition state `∣C_n⟩` is a
`+1`-eigenvector of every standard cluster stabilizer

```
K_j = Z_{j-1} X_j Z_{j+1}     (j = 0, …, n-1;  K_0 = X_0 Z_1,  K_{n-1} = Z_{n-2} X_{n-1})
```

(`clusterStab`, `Qhl/Register/GraphState.lean`) — so the output of the
verified program meets the abstract graph-state specification of the cluster
state, not only the coordinate formula `clusterState_eq_sum`.  What is proved
here are the `n` eigenvalue equations; that the `n` stabilizers determine
`∣C_n⟩` uniquely up to phase is the standard stabilizer-formalism fact and is
not formalized. -/
theorem clusterState_stabilized (j : Fin n) :
    clusterStab n j (clusterVec n) = clusterVec n :=
  clusterStab_clusterVec n j

end Qhl.ClusterStateTriple

#print axioms Qhl.ClusterStateTriple.clusterState_stabilized

namespace Qhl.ClusterStateTriple
open Finset Syntax
variable (n : ℕ) [NeZero n]

noncomputable abbrev hadamardFormula (k : ℕ → ℕ) :=
  ambientProductFormula (fun s => hadFam n (k s))

noncomputable abbrev clusterStateFormula (k : ℕ → ℕ) :
    FormalState ℕ (QubitD n) (fun _ => univ) :=
  FormalState.productSum n (fun m s => (Real.sqrt 2 : ℂ)⁻¹ ^ n * czSign n (k s) m)
    (fun m _ i => qbit (m i))

noncomputable abbrev clusterFormula (k : ℕ → ℕ) :=
  QuantumPredicate.state (clusterStateFormula n k)

theorem clusterStateFormula_eval (k : ℕ → ℕ) (s : ℕ) :
    (clusterStateFormula n k).eval s = clusterFam n (k s) := by
  rw [clusterStateFormula, FormalState.eval_productSum, clusterFam_eq_sum]
  simp only [prodV_qbit]

theorem clusterFormula_defined (k : ℕ → ℕ) (s : ℕ) :
    (clusterFormula n k).Defined s := by
  refine ⟨FormalState.exists_productSum _ _ _ _, ?_⟩
  rw [clusterStateFormula_eval]
  exact norm_clusterFam n (k s)

theorem clusterFormula_eval (k : ℕ → ℕ) (s : ℕ) :
    (clusterFormula n k).eval s = outerLM (clusterFam n (k s)) (clusterFam n (k s)) := by
  simp only [clusterFormula, QuantumPredicate.eval_state, clusterStateFormula_eval]

theorem clusterFormula_source (k : ℕ → ℕ) (φ : ℕ → Prop) :
    (clusterFormula n k).toSource φ = CQAssertion.ofAssn
      (Assn.ofStateFam (fun s => clusterFam n (k s)) (fun s => norm_clusterFam n (k s))) φ :=
  QuantumPredicate.toSource_eq_of_eval _ (clusterFormula_defined n k) _
    (clusterFormula_eval n k) φ

/-- Complete assertions at the two closed state-family cuts. -/
noncomputable abbrev hadamardAssertion (k : ℕ → ℕ)
    (φ : ClassicalFormula ℕ (QubitD n)) : AssertionFormula ℕ (QubitD n) :=
  ⟨φ, fun _ => univ, hadamardFormula n k⟩

noncomputable abbrev clusterAssertion (k : ℕ → ℕ)
    (φ : ClassicalFormula ℕ (QubitD n)) : AssertionFormula ℕ (QubitD n) :=
  ⟨φ, fun _ => univ, clusterFormula n k⟩

def counterAt (bound : ℕ) : ClassicalFormula ℕ (QubitD n) :=
  .and .truth (.relation "counter = bound" (fun k : ℕ => k = bound)
    (.parameter "counter" id))

theorem hadamardFormulaDeriv :
    TotDerivable (hadamardAssertion n (fun _ => 0) .truth).toSource
      (hLayer n) (hadamardAssertion n (fun _ => n) (counterAt n n)).toSource := by
  apply QuantumPredicate.countedClosed
    (hF := fun k => defined_ambientProductFormula _ (fun s => norm_hadFam n (k s)))
    CounterLens.nat n .truth (hadamardFormula n)
    (fun k s v => by simp only [hadamardFormula, eval_ambientProductFormula] <;> rfl)
    (.unitary 1 (hReg n) (hGate n)) (fun _ _ => Iff.rfl) ?_ (by trivial)
  apply productUnitary (hReg n) (hGate n)
    (φ := .and .truth (ClassicalFormula.counterBelow CounterLens.nat (fun _ => n)))
    (fun s i => norm_hadFam n (s+1) i)
  intro s hs
  simp only [ClassicalFormula.counterBelow, ClassicalFormula.eval, ClassicalTerm.eval] at hs
  refine ⟨(Reg.single (cell n s)).inj, ?_⟩
  change True ∧ s < n at hs
  change regLift (Reg.single (cell n s)) (singleGate (QubitD n) (cell n s) H)
    (prodV (QubitD n) (hadFam n s)) = prodV (QubitD n) (hadFam n (s+1))
  rw [regLift_singleGate_prodV, hadFam_ctrl n hs.2, H_q0, hadFam_step n hs.2]

theorem czChainFormulaDeriv :
    TotDerivable (clusterAssertion n (fun _ => 0) .truth).toSource
      (czChain n)
      (clusterAssertion n (fun _ => n-1) (counterAt n (n-1))).toSource := by
  have hd (s : ℕ) (h : s < n-1) : Function.Injective (czReg n s) := by
    have hlt : s+1 < n := by omega
    exact (Reg.pair _ _ (cell_ne n (by omega) hlt (by omega))).inj
  apply QuantumPredicate.countedClosed (hF := clusterFormula_defined n)
    CounterLens.nat (n-1) .truth (clusterFormula n)
    (fun k s v => by simp only [clusterFormula_eval] <;> rfl)
    (.unitary 2 (czReg n) (czGate n)) (fun _ _ => Iff.rfl) ?_ (by trivial)
  apply QuantumPredicate.unitary_stateFormula (czReg n) (czGate n)
    (clusterStateFormula n CounterLens.nat.get)
    (clusterStateFormula n (fun s => CounterLens.nat.get s + 1))
    (.and .truth (ClassicalFormula.counterBelow CounterLens.nat (fun _ => n-1))) (fun s h => by
      simp only [ClassicalFormula.counterBelow, ClassicalFormula.eval, ClassicalTerm.eval] at h
      exact hd s h.2)
  intro s hs
  simp only [ClassicalFormula.counterBelow, ClassicalFormula.eval, ClassicalTerm.eval] at hs
  simp only [clusterStateFormula_eval]
  have hlt : s+1 < n := by have hk : s < n-1 := hs.2; omega
  have hne : cell n s ≠ cell n (s+1) := cell_ne n (by omega) hlt (by omega)
  rw [show czGate n s = pairGate (cell n s) (cell n (s+1)) hne CZ from by
    simp only [czGate]; rw [dif_pos hne]]
  exact clusterFam_step_cell hlt (cell_eq_mk n (by omega)) (cell_eq_mk n hlt) hne

/-- Composition of the two formula loop proofs at the all-plus state. -/
theorem clusterFormulaDeriv :
    TotDerivable (hadamardAssertion n (fun _ => 0) .truth).toSource
      (clusterProg n) (clusterAssertion n (fun _ => n-1) .truth).toSource := by
  refine .seq (hadamardFormulaDeriv n)
    (.conseqDomain ?_ (czChainFormulaDeriv n) ?_)
  · apply QuantumPredicate.domainEntails_of_eval
    · intro s _
      exact ⟨trivial, clusterFormula_defined n _ s⟩
    · intro s _
      rw [eval_ambientProductFormula, clusterFormula_eval, hadFam_full, clusterFam_zero]
      exact le_rfl
  · exact QuantumPredicate.domainEntails_of_eval _ _ _ _
      (fun s h => ⟨trivial, h.2⟩) (fun _ _ => le_rfl)

/-- The original zero-to-cluster specification is the formula interpretation. -/
theorem clusterSourceDeriv :
    TotDerivable
      (CQAssertion.ofAssn (allZerosA (QubitL n) ℕ) (fun _ => True))
      (clusterProg n)
      (CQAssertion.ofAssn (Assn.ofState (clusterVec n) (norm_clusterVec n))
        (fun _ => True)) := by
  have h := clusterFormulaDeriv n
  change TotDerivable ((hadamardFormula n (fun _ => 0)).toSource (fun _ => True))
    (clusterProg n) ((clusterFormula n (fun _ => n-1)).toSource (fun _ => True)) at h
  rw [toSource_ambientProductFormula _ (fun s => norm_hadFam n 0),
    clusterFormula_source] at h
  simpa only [hadFam_zero, allZerosA, allZerosOn, clusterVec, Assn.ofStateFam,
    Assn.ofState] using h

theorem clusterSourceValid :
    validTot (allZerosA (QubitL n) ℕ) (clusterProg n)
      (Assn.ofState (clusterVec n) (norm_clusterVec n)) := by
  simpa only [CQAssertion.toAssn_ofAssn_true] using (clusterSourceDeriv n).sound

theorem clusterValid : validTot (allZerosA (QubitL n) ℕ) (clusterProg n)
    (Assn.ofState (clusterVec n) (norm_clusterVec n)) := clusterSourceValid n

end Qhl.ClusterStateTriple
#print axioms Qhl.ClusterStateTriple.clusterFormulaDeriv
#print axioms Qhl.ClusterStateTriple.clusterSourceValid
