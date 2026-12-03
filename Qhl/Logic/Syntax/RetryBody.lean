import Qhl.Logic.Syntax.SelectedMeasurement
import Qhl.Logic.Syntax.AssertionTransformers

/-! The four primitive steps of a retry attempt. Every backward cut is obtained
by a recursive formula transformer; the closed loop invariant is supplied by
the caller. This is a derived source-rule interface, not a correctness lemma
for a particular retry algorithm. -/
namespace Qhl.Syntax.QuantumPredicate
open Finset
variable {L : Type*} [Fintype L] [DecidableEq L]
  {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Inhabited (D i)] {σ : Type*} {a k j m : ℕ}

theorem retryBody (B : QuantumPredicate σ D (fun _ => univ))
    (hB : ∀ s, B.Defined s) (ψ : σ → Prop)
    (reset : Reg L a) (rU : RegExpr σ L k)
    (U : ∀ s, UnitaryOp (TSpace D (rU s))) (rM : RegExpr σ L j)
    (M : ∀ s, QMeasure m (TSpace D (rM s)))
    (x : SourceVariable σ (Fin m)) (inc : σ → σ) (S : σ → Fin m → Bool)
    (hS : ∀ i s, S (x.set i s) = S s) :
    TotDerivable
      (((((B.toSource ψ).subst inc).measureSelectedPreSource
        rM M x.set S).unitaryPreSource rU U).initPreSource (fun _ => reset.sig))
      (.seq (.init (fun _ => reset.sig))
        (.seq (.unitary k rU U) (.seq (.measure m j rM M x.set) (.assign inc))))
      (B.toSource ψ) := by
  let C := B.subst inc
  let φ := fun s => ∀ i, S s i = true → ψ (inc (x.set i s))
  let P := C.selectedPre rM M x.set S
  let Q := P.unitaryPre (GateOn.ofRegister rU U (fun _ => subset_univ _))
  have hC : ∀ s, C.Defined s := fun s => (defined_subst B inc s).mpr (hB _)
  have hinit := initializationDeriv reset Q φ
  have hunitary := unitaryDeriv P φ rU U
  have hmeasure := selectedDeriv C hC (fun s => ψ (inc s)) rM M x S hS
  have hassign : TotDerivable (C.toSource (fun s => ψ (inc s))) (.assign inc)
      (B.toSource ψ) := by
    rw [toSource_subst]
    exact .assign inc _
  have result := hinit.seq (hunitary.seq (hmeasure.seq hassign))
  change TotDerivable ((initializationPre reset Q).toSource φ) _ _ at result
  dsimp only [Q, P, φ] at result
  rw [toSource_initializationPre, toSource_unitaryPre,
    toSource_selectedPre_of_total C hC (fun s => ψ (inc s)) rM M x.set S] at result
  dsimp only [C] at result
  rw [toSource_subst B ψ inc] at result
  exact result

end Qhl.Syntax.QuantumPredicate
