import Qhl.Examples.QFTCoherentTriple

/-! The arbitrary-input Fourier contract follows from the closed coherent
profile derivation. Exact circuit/Fourier identities remain in QFTProgramData.
-/
namespace Qhl.QFTCompleteSource
open Qhl Finset
variable (n : ℕ) [NeZero n]

/-- The original program with its independently specified Fourier target. -/
theorem qftAllInputDeriv (ψ : HS (QubitD n) (univ : Finset (QubitL n))) (hψ : ‖ψ‖ = 1) :
    TotDerivable
      (CQAssertion.ofAssn (Assn.ofState ψ hψ) (fun _ => True)) (QFTTriple.qftCir n)
      (CQAssertion.ofAssn
        (Assn.ofState ((qftOp n : EndM (QubitD n) (univ : Finset (QubitL n))) ψ)
          (norm_eq_one_of_isUnitary (qftOp n).isUnitary hψ)) (fun _ => True)) :=
  QFTCoherentSource.qftDeriv n ψ hψ


theorem qftAllInputValid (ψ : HS (QubitD n) (univ : Finset (QubitL n))) (hψ : ‖ψ‖ = 1) :
    validTot (Assn.ofState ψ hψ) (QFTTriple.qftCir n)
      (Assn.ofState ((qftOp n : EndM (QubitD n) (univ : Finset (QubitL n))) ψ)
        (norm_eq_one_of_isUnitary (qftOp n).isUnitary hψ)) := by
  simpa only [CQAssertion.toAssn_ofAssn_true] using (qftAllInputDeriv n ψ hψ).sound
end Qhl.QFTCompleteSource

namespace Qhl.QFTComplete
open Finset
variable (n : ℕ) [NeZero n]

theorem qftAllInputValid (ψ : HS (QubitD n) (univ : Finset (QubitL n))) (hψ : ‖ψ‖ = 1) :
    validTot (σT := ℕ × ℕ) (Assn.ofState ψ hψ) (QFTTriple.qftCir n)
      (Assn.ofState ((qftOp n : EndM (QubitD n) (univ : Finset (QubitL n))) ψ)
        (norm_eq_one_of_isUnitary (qftOp n).isUnitary hψ)) := by
  exact QFTCompleteSource.qftAllInputValid n ψ hψ

end Qhl.QFTComplete

#print axioms Qhl.QFTCompleteSource.qftAllInputDeriv
