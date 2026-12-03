import Qhl.Logic.Source.Rules
import Qhl.Program.GhostParameters

/-! Store transport of source derivations. The proof preserves source constructors,
including the joint invariant/rank premise of total loops. -/
namespace Qhl
universe u
variable {L : Type*} [Fintype L] [DecidableEq L]
variable {D : L → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [∀ i, Inhabited (D i)]

/-- Read a source assertion through a classical store projection. -/
def CQAssertion.pull {σ τ : Type*} (A : CQAssertion σ D) (g : τ → σ) :
    CQAssertion τ D where
  classical s := A.classical (g s)
  defined s := A.defined (g s)
  quantum := ⟨fun s => A.quantum.op (g s), fun s => A.quantum.isEffect (g s)⟩

omit [∀ i, Inhabited (D i)] in
/-- Domain-guarded entailment is preserved by arbitrary store pullback. -/
theorem CQAssertion.domainEntails_pull {σ τ : Type*} {A B : CQAssertion σ D}
    (g : τ → σ) (h : A.DomainEntails B) : (A.pull g).DomainEntails (B.pull g) :=
  ⟨fun s => h.1 (g s), fun s => h.2 (g s)⟩

private theorem assertion_ext {σ : Type*} {A B : CQAssertion σ D}
    (hc : A.classical = B.classical) (hd : A.defined = B.defined)
    (hq : ∀ s, A.quantum.op s = B.quantum.op s) : A = B := by
  have hq' : A.quantum = B.quantum := Assn.ext (funext hq)
  cases A; cases B; cases hc; cases hd; cases hq'; rfl

/-- Pullback commutes with the all-outcome sum when every actual update
projects to the corresponding formal update. -/
theorem CQAssertion.pull_measureAllPreSource {σ τ : Type*} {m k : Nat}
    (A : CQAssertion σ D) (g : τ → σ) (r : RegExpr σ L k)
    (M : ∀ s, QMeasure m (TSpace D (r s))) (upd : Fin m → σ → σ)
    (upd' : Fin m → τ → τ) (hu : ∀ i s, g (upd' i s) = upd i (g s)) :
    (A.measureAllPreSource r M upd).pull g =
      (A.pull g).measureAllPreSource (fun s => r (g s)) (fun s => M (g s)) upd' := by
  apply assertion_ext
  · funext s
    simp [pull, measureAllPreSource, hu]
  · funext s
    simp [pull, measureAllPreSource, hu]
  · intro s
    change (if h : Function.Injective (r (g s)) then _ else 0) =
      (if h : Function.Injective (r (g s)) then _ else 0)
    split
    · apply Finset.sum_congr rfl
      intro i _
      simp [pull, hu]
    · rfl

private def liftVariable {σ τ V : Type*} (l : StoreLens τ σ)
    (hgp : ∀ s t, l.get (l.put s t) = t)
    (hpg : ∀ s, l.put s (l.get s) = s)
    (hpp : ∀ s t v, l.put (l.put s t) v = l.put s v)
    (x : SourceVariable σ V) : SourceVariable τ V where
  get s := x.get (l.get s)
  set v s := l.put s (x.set v (l.get s))
  get_set v s := by simp only [hgp, x.get_set]
  set_get s := by rw [x.set_get, hpg]
  set_set v w s := by rw [hgp, x.set_set, hpp]

omit [∀ i, Inhabited (D i)] in
private theorem frame_pull {σ τ : Type*} (l : StoreLens τ σ)
    (hgp : ∀ s t, l.get (l.put s t) = t)
    (P : Prog σ D) (K : σ → EndM D Finset.univ) (h : P.KrausFrame K) :
    (P.mapStore l).KrausFrame (fun s => K (l.get s)) := by
  induction P with
  | skip => trivial
  | assign f => intro s; simpa only [hgp] using h (l.get s)
  | init S => exact fun s => h (l.get s)
  | unitary k r U => exact fun s => h (l.get s)
  | measure m k r M upd =>
    exact ⟨fun s => h.1 (l.get s), fun i s => by simpa only [hgp] using h.2 i (l.get s)⟩
  | seq P Q ihP ihQ => exact ⟨ihP h.1, ihQ h.2⟩
  | ite b P Q ihP ihQ => exact ⟨ihP h.1, ihQ h.2⟩
  | «while» b P ih => exact ih h

omit [Fintype L] [DecidableEq L] [∀ i, Inhabited (D i)] in
private theorem parameters_pull {σ τ E : Type*} (l : StoreLens τ σ)
    (hgp : ∀ s t, l.get (l.put s t) = t)
    (P : Prog σ D) (e : σ → E) (h : P.PreservesParameters e) :
    (P.mapStore l).PreservesParameters (fun s => e (l.get s)) := by
  induction P with
  | skip => trivial
  | assign f => intro s; simpa only [hgp] using h (l.get s)
  | init S => trivial
  | unitary k r U => trivial
  | measure m k r M upd => intro i s; simpa only [hgp] using h i (l.get s)
  | seq P Q ihP ihQ => exact ⟨ihP h.1, ihQ h.2⟩
  | ite b P Q ihP ihQ => exact ⟨ihP h.1, ihQ h.2⟩
  | «while» b P ih => exact ih h

private def ghostLens {σ τ : Type*} (l : StoreLens τ σ) :
    StoreLens (τ × Int) (σ × Int) where
  get s := (l.get s.1, s.2)
  put s t := (l.put s.1 t.1, t.2)

omit [Fintype L] [DecidableEq L] [∀ i, Inhabited (D i)] in
private theorem mapStore_ghost {σ τ : Type*} (l : StoreLens τ σ) (P : Prog σ D) :
    (P.mapStore (StoreLens.fst (R := Int))).mapStore (ghostLens l) =
      (P.mapStore l).mapStore (StoreLens.fst (R := Int)) := by
  induction P with
  | seq P Q ihP ihQ => simp only [Prog.mapStore, ihP, ihQ]
  | ite b P Q ihP ihQ => simp only [Prog.mapStore, ihP, ihQ]; rfl
  | «while» b P ih => simp only [Prog.mapStore, ih]; rfl
  | _ => rfl

/-- A lawful classical store lens transports a source derivation by rebuilding
its constructors. No semantic-validity-to-derivation principle is used. -/
theorem TotDerivable.mapStore_pull {σ : Type u} {A B : CQAssertion σ D}
    {P : Prog σ D} (h : TotDerivable A P B) :
    ∀ {τ : Type u} (l : StoreLens τ σ)
      (_hgp : ∀ s t, l.get (l.put s t) = t)
      (_hpg : ∀ s, l.put s (l.get s) = s)
      (_hpp : ∀ s t v, l.put (l.put s t) v = l.put s v),
      TotDerivable (A.pull l.get) (P.mapStore l) (B.pull l.get) := by
  induction h with
  | skip A => intro τ l hgp hpg hpp; exact .skip _
  | assign f A =>
    intro τ l hgp hpg hpp
    have he : (A.subst f).pull l.get = (A.pull l.get).subst
        (fun s => l.put s (f (l.get s))) := by
      apply assertion_ext <;> simp [CQAssertion.pull, CQAssertion.subst, Assn.comp, hgp]
    rw [he]
    exact .assign _ _
  | initProg S A =>
    intro τ l hgp hpg hpp
    exact .initProg (fun s => S (l.get s)) (A.pull l.get)
  | unitary r U A =>
    intro τ l hgp hpg hpp
    exact .unitary (fun s => r (l.get s)) (fun s => U (l.get s)) (A.pull l.get)
  | measureAll r M x A =>
    intro τ l hgp hpg hpp
    let y := liftVariable l hgp hpg hpp x
    have hu : ∀ i s, l.get (y.set i s) = x.set i (l.get s) := fun i s => hgp s _
    change TotDerivable ((A.measureAllPreSource r M x.set).pull l.get) _ _
    rw [A.pull_measureAllPreSource l.get r M x.set y.set hu]
    exact .measureAll _ _ y (A.pull l.get)
  | @mask σ A B P b h ih =>
    intro τ l hgp hpg hpp
    exact .mask (B := B.pull l.get) (fun s => b (l.get s)) (ih l hgp hpg hpp)
  | seq h₁ h₂ ih₁ ih₂ =>
    intro τ l hgp hpg hpp
    exact .seq (ih₁ l hgp hpg hpp) (ih₂ l hgp hpg hpp)
  | cond b h₁ h₀ ih₁ ih₀ =>
    intro τ l hgp hpg hpp
    exact .cond (fun s => b (l.get s)) (ih₁ l hgp hpg hpp) (ih₀ l hgp hpg hpp)
  | @whileLoop σ A P b t hb hBody ihBody =>
    intro τ l hgp hpg hpp
    apply TotDerivable.whileLoop (A := A.pull l.get)
      (fun s => b (l.get s)) (fun s => t (l.get s))
      (fun s => hb (l.get s))
    have hg := ihBody (ghostLens l)
      (fun s v => by simp [ghostLens, hgp])
      (fun s => by simp [ghostLens, hpg])
      (fun s v w => by simp [ghostLens, hpp])
    rw [mapStore_ghost] at hg
    simpa only [CQAssertion.mergedGhostPre, CQAssertion.mergedGhostPost,
      CQAssertion.pull, CQAssertion.withGhost, CQAssertion.withClassical,
      ghostLens] using hg
  | conseqDomain hpre h hpost ih =>
    intro τ l hgp hpg hpp
    exact .conseqDomain (CQAssertion.domainEntails_pull _ hpre)
      (ih l hgp hpg hpp) (CQAssertion.domainEntails_pull _ hpost)
  | accum2Sub φ ψ A B K hK P hf hd hs ih =>
    intro τ l hgp hpg hpp
    exact .accum2Sub (fun s => φ (l.get s)) (fun s => ψ (l.get s))
      (fun i => (A i).pull l.get) (fun i => (B i).pull l.get)
      (fun s => K (l.get s)) (fun s => hK (l.get s)) (P.mapStore l)
      (fun i => frame_pull l hgp P _ (hf i)) (fun s => hd (l.get s))
      (fun i => ih i l hgp hpg hpp)
  | accum1 φ ψ A B K J hK hJ P hf he hd hs ih =>
    intro τ l hgp hpg hpp
    exact .accum1 (fun s => φ (l.get s)) (fun i s => ψ i (l.get s))
      (fun i => (A i).pull l.get) (B.pull l.get) (fun s => K (l.get s))
      (fun s => J (l.get s)) (fun s => hK (l.get s)) (fun s => hJ (l.get s))
      (P.mapStore l) (fun i => frame_pull l hgp P _ (hf i))
      (fun s => he (l.get s)) (fun s => hd (l.get s)) (fun i => ih i l hgp hpg hpp)


/-- Add a read-only classical field to a source-certified program. -/
theorem TotDerivable.withReadOnly {σ R : Type u} {A B : CQAssertion σ D}
    {P : Prog σ D} (h : TotDerivable A P B) :
    TotDerivable (A.pull (Prod.fst : σ × R → σ))
      (P.mapStore StoreLens.fst) (B.pull Prod.fst) :=
  h.mapStore_pull StoreLens.fst (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
end Qhl

#print axioms Qhl.TotDerivable.mapStore_pull
