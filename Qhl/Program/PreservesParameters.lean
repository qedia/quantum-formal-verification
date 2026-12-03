import Qhl.Program.GhostParameters
import Qhl.Program.For

/-! # Syntactic parameter preservation through store lenses and finite sequences -/

namespace Qhl.Prog.PreservesParameters

variable {L : Type*} [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)]

/-- A finite sequence preserves every parameter preserved by its commands. -/
theorem forProg {S E ι : Type*} (l : List ι) (C : ι → Prog S D) (e : S → E)
    (hC : ∀ i, (C i).PreservesParameters e) :
    (Qhl.forProg l C).PreservesParameters e := by
  induction l with
  | nil => trivial
  | cons i l ih => exact ⟨hC i, ih⟩

/-- A frame expressed through a store lens is preserved when every permitted
inner-store update preserves it. This inspects literal writes, not executions. -/
theorem mapStore {S T E F : Type*} (l : StoreLens T S)
    (e : S → E) (f : T → F)
    (hput : ∀ σ τ, e τ = e (l.get σ) → f (l.put σ τ) = f σ)
    (P : Prog S D) (hp : P.PreservesParameters e) :
    (P.mapStore l).PreservesParameters f := by
  induction P with
  | «skip» => trivial
  | «assign» g => intro σ; exact hput σ _ (hp (l.get σ))
  | «init» S => trivial
  | «unitary» k r U => trivial
  | «measure» k n r M upd => intro i σ; exact hput σ _ (hp i (l.get σ))
  | «seq» P Q ihP ihQ => exact ⟨ihP hp.1, ihQ hp.2⟩
  | «ite» b P Q ihP ihQ => exact ⟨ihP hp.1, ihQ hp.2⟩
  | «while» b P ih => exact ih hp

end Qhl.Prog.PreservesParameters
