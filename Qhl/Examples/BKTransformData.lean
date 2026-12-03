import Qhl.Logic.Source.CountedStateChain
import Qhl.Logic.Source.ProductStateFam
import Qhl.Logic.Soundness
import Qhl.Logic.CountedStateChain
import Qhl.Logic.Frame
import Qhl.Gate.Phase
import Qhl.Register.Qubits
import Qhl.Register.BravyiKitaev
import Qhl.Register.BKSets
import Qhl.Logic.WpChain


/-! The unchanged BK program, endpoint states, and independently defined target. -/
namespace Qhl.BKTransform
open Qhl Qhl.BravyiKitaev Finset
open scoped ComplexInnerProductSpace ComplexOrder NNReal ENNReal
section
variable (x : ℕ) (f : Fin (2 ^ x) → Bool)

/-- The rung guard (R-Cond), read entirely from the store: block `σ.2`
belongs to level `σ.1` iff `(σ.2+1)·2^{σ.1+1} ≤ 2^x` — the network guard
`liveG`. -/
def bK (σ : ℕ × ℕ) : Bool := decide (liveG x σ.1 σ.2)

/-- The two-cell register expression of the rung (W3): the `CNOT`'s
(control, target) cells, computed classically from the store — the level
`σ.1` and the block `σ.2`. All `n`-dependence lives here and in the guards;
the gate itself is the constant-arity `CNOT`. -/
def regE : RegExpr (ℕ × ℕ) (QubitL (2 ^ x)) 2 :=
  fun σ => ![cellC x σ.1 σ.2, cellT x σ.1 σ.2]

/-- The bundled `CNOT` on the tuple space of the rung's register. Because
every cell of the world is a qubit, this is one and the same gate for every
store value — at a live store it is definitionally the library
`pairGate … CNOT` (`regLift_regE_of_live`). -/
noncomputable def gateE (σ : ℕ × ℕ) :
    UnitaryOp (TSpace (QubitD (2 ^ x)) (regE x σ)) :=
  euclCongrOp (piFinTwoEquiv fun _ => Bool).symm CNOT

/-- `Dist(q̄)` at a live store value: the two computed cells are distinct. -/
theorem distE_of_live {σ : ℕ × ℕ} (hlive : liveG x σ.1 σ.2) :
    Function.Injective (regE x σ) :=
  (Reg.pair (cellC x σ.1 σ.2) (cellT x σ.1 σ.2)
    (cellC_ne_cellT_of_live hlive)).inj

/-- At a live store value, the rung's cylindrical extension is the library
two-cell gate lift: register and gate collapse to `Reg.pair`/`pairGate`
(proof-irrelevant repackaging, definitional). -/
theorem regLift_regE_of_live {σ : ℕ × ℕ} (hlive : liveG x σ.1 σ.2)
    (h : Function.Injective (regE x σ)) :
    regLift ⟨regE x σ, h⟩ (gateE x σ)
      = regLift
          (Reg.pair (cellC x σ.1 σ.2) (cellT x σ.1 σ.2)
            (cellC_ne_cellT_of_live hlive))
          (pairGate (D := QubitD (2 ^ x)) (cellC x σ.1 σ.2) (cellT x σ.1 σ.2)
              (cellC_ne_cellT_of_live hlive) CNOT :
            TSpace (QubitD (2 ^ x))
                (Reg.pair (cellC x σ.1 σ.2) (cellT x σ.1 σ.2)
                  (cellC_ne_cellT_of_live hlive)).toFun →ₗ[ℂ] _) := rfl

/-- The rung: the guarded `CNOT` — `if (σ.2+1)·2^{σ.1+1} ≤ 2^x then
(q_c, q_t) *= CNOT else skip`, everything read from the store. -/
noncomputable def rung : Prog (ℕ × ℕ) (QubitD (2 ^ x)) :=
  Prog.ite (bK x) (Prog.unitary 2 (regE x) (gateE x)) Prog.skip

/-- One level of the network: the counted `while` over the rung counter
(the second store component) with the constant bound `2^x` — every block of
every level satisfies `k < 2^x`. -/
noncomputable def levelProg : Prog (ℕ × ℕ) (QubitD (2 ^ x)) :=
  countedProg (CounterLens.snd ℕ) (fun _ => 2 ^ x) (rung x)

/-- The outer loop guard `ℓ < x`. -/
def gd (σ : ℕ × ℕ) : Bool := decide (σ.1 < x)

/-- The outer loop body: one level, then `ℓ := ℓ + 1`. -/
noncomputable def body : Prog (ℕ × ℕ) (QubitD (2 ^ x)) :=
  (levelProg x).seq (Prog.assign fun σ => (σ.1 + 1, σ.2))

/-- **The Bravyi–Kitaev basis-change program**:
`ℓ := 0; while ℓ < x do (k := 0; while k < 2^x do rung; k := k+1 od);
ℓ := ℓ + 1 od`. -/
noncomputable def bkProg : Prog (ℕ × ℕ) (QubitD (2 ^ x)) :=
  (Prog.assign fun σ => (0, σ.2)).seq (Prog.while (gd x) (body x))

/-- The input basis ket `∣f⟩` in product form. -/
noncomputable def ψIn : HS (QubitD (2 ^ x)) (univ : Finset (QubitL (2 ^ x))) :=
  prodV (QubitD (2 ^ x)) fun i => qbit (f i)

/-- The output basis ket `∣bkVec x f⟩` in product form. -/
noncomputable def ψOut : HS (QubitD (2 ^ x)) (univ : Finset (QubitL (2 ^ x))) :=
  prodV (QubitD (2 ^ x)) fun i => qbit (bkVec x f i)

theorem norm_ψIn : ‖ψIn x f‖ = 1 := norm_prodV_eq_one _ fun _ => norm_qbit _

theorem norm_ψOut : ‖ψOut x f‖ = 1 := norm_prodV_eq_one _ fun _ => norm_qbit _

/-- The precondition "the register is in the basis ket `∣f⟩`". -/
noncomputable def Pin : Assn (ℕ × ℕ) (QubitD (2 ^ x)) :=
  Assn.ofState (ψIn x f) (norm_ψIn x f)

/-- The postcondition "the register is in the basis ket `∣bkVec x f⟩`". -/
noncomputable def Qout : Assn (ℕ × ℕ) (QubitD (2 ^ x)) :=
  Assn.ofState (ψOut x f) (norm_ψOut x f)

/-- A product of `qbit` factors is the computational basis ket of its bit
vector (library `prodV_single`, CoqQ `t2tv_tuple`): the endpoints are honest
deltas. -/
theorem prodV_qbit_eq_deltav (v : Fin (2 ^ x) → Bool) :
    prodV (QubitD (2 ^ x)) (W := (univ : Finset (QubitL (2 ^ x))))
        (fun i => qbit (v i))
      = deltav (QubitD (2 ^ x)) fun i => v (i : QubitL (2 ^ x)) :=
  prodV_single (QubitD (2 ^ x)) _

/-- A concrete input the precondition accepts with all of its mass: the pure
basis state `∣f⟩⟨f∣` at store `(0, 0)`. -/
noncomputable def inputState : CQState (ℕ × ℕ) (QubitD (2 ^ x)) :=
  ⟨(0, 0), ⟨outerLM (ψIn x f) (ψIn x f), isPositive_outerLM_self _⟩⟩

/-- **The precondition is satisfiable**: it has expectation `1` — the full
mass — in the concrete pure basis input, so the triple is not vacuous. -/
theorem bkPre_expect_one : expectE (Pin x f).op (inputState x f) = 1 := by
  have hin : (⟪ψIn x f, ψIn x f⟫ : ℂ) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_ψIn]
    norm_num
  rw [expectE, expect,
    show (inputState x f).q.op = outerLM (ψIn x f) (ψIn x f) from rfl,
    show (Pin x f).op (inputState x f).cls = outerLM (ψIn x f) (ψIn x f) from rfl,
    trace_outerLM_comp, outerLM_apply, inner_smul_right, hin]
  simp

end

def basisBitsEquiv (x : ℕ) :
    (↥(univ : Finset (QubitL (2 ^ x))) → Bool) ≃ (Fin (2 ^ x) → Bool) where
  toFun f i := f ⟨i, mem_univ i⟩
  invFun f i := f i.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- The independent BK basis permutation. -/
noncomputable def bkUnitary (x : ℕ) : UnitaryOp (HS (QubitD (2 ^ x)) univ) :=
  permOp ((basisBitsEquiv x).trans ((bkEquiv x).trans (basisBitsEquiv x).symm))

theorem bkUnitary_basis (x : ℕ) (f : Fin (2 ^ x) → Bool) :
    (bkUnitary x : EndM (QubitD (2 ^ x)) univ) (ψIn x f) = ψOut x f := by
  change (bkUnitary x : EndM (QubitD (2 ^ x)) univ)
    (prodV (QubitD (2 ^ x)) (fun i => qbit (f i))) =
    prodV (QubitD (2 ^ x)) (fun i => qbit (bkVec x f i))
  rw [prodV_qbit_eq_deltav, prodV_qbit_eq_deltav]
  exact permOp_single _ _ _

end Qhl.BKTransform
