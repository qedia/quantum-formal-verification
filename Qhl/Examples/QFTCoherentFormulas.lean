import Qhl.Register.QFTCoherentProfile
import Qhl.Logic.Syntax.CoherentProductState
import Qhl.Logic.Syntax.Counted

/-! Closed coherent QFT profiles as sums of explicit local tensor states. -/
namespace Qhl.QFTCoherentSource
open Finset Syntax QFTCoherentProfile
variable (n : ℕ) [NeZero n] {σ : Type*}
variable (ψ : HS (QubitD n) univ)

noncomputable abbrev profileFormula (fam : (Fin n → Bool) → σ → Fin n → 𝕢) :
    QuantumPredicate σ (QubitD n) (fun _ => univ) :=
  .state (FormalState.productSum n (fun m _ => ψ m) (fun m => fam (bitsEquiv n m)))

theorem profileFormula_eval (fam : (Fin n → Bool) → σ → Fin n → 𝕢) (s : σ) :
    (profileFormula n ψ fam).eval s =
      outerLM (combine n ψ (fun b => prodV (QubitD n) (W := univ) (fam b s)))
        (combine n ψ (fun b => prodV (QubitD n) (W := univ) (fam b s))) := by
  simp only [profileFormula, QuantumPredicate.eval_state, FormalState.eval_productSum, combine]

theorem profileFormula_defined (fam : (Fin n → Bool) → σ → Fin n → 𝕢)
    (hnorm : ∀ s, ‖combine n ψ (fun b => prodV (QubitD n) (W := univ) (fam b s))‖ = 1)
    (s : σ) : (profileFormula n ψ fam).Defined s := by
  refine ⟨FormalState.exists_productSum _ _ _ _, ?_⟩
  rw [FormalState.eval_productSum]
  exact hnorm s

noncomputable abbrev stageFormula (k : σ → ℕ) :=
  profileFormula n ψ (fun b s => qftStageFam n b (k s))

noncomputable abbrev ladderFormula (k j : σ → ℕ) :=
  profileFormula n ψ (fun b s => qftLadderFamN n b (k s) (j s))

noncomputable abbrev reversalFormula (k : σ → ℕ) :=
  profileFormula n ψ (fun b s => qftRevFamN n b (k s))

variable (hψ : ‖ψ‖ = 1)
include hψ

theorem stageFormula_defined (k : σ → ℕ) (s : σ) :
    (stageFormula n ψ k).Defined s :=
  profileFormula_defined n ψ _ (fun s => (norm_stage n ψ (k s)).trans hψ) s

theorem ladderFormula_defined (k j : σ → ℕ) (s : σ) :
    (ladderFormula n ψ k j).Defined s :=
  profileFormula_defined n ψ _ (fun s => (norm_ladder n ψ (k s) (j s)).trans hψ) s

theorem reversalFormula_defined (k : σ → ℕ) (s : σ) :
    (reversalFormula n ψ k).Defined s :=
  profileFormula_defined n ψ _ (fun s => (norm_reversal n ψ (k s)).trans hψ) s

end Qhl.QFTCoherentSource
