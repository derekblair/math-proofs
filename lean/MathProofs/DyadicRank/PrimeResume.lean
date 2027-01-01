import MathProofs.DyadicRank.PrimeController
import MathProofs.DyadicRank.PrimeRegisters

/-! The charged drain and the bounded controller agree at each
cursor, including both endpoints. The proof uses the order of the
actual workspace updates, with no commutation hypothesis. -/
noncomputable section
namespace DyadicRank.Radix.PrimeTape
open Arena Cache.Slots.Deferred
variable {W : Type} {b k B t : ℕ} {f : WorkingOracle W} {w : W}
    {qs : List ℕ} {h : ∀ q ∈ qs, q.Prime}

private theorem peel (b k B : ℕ) (f : WorkingOracle W) (w : W) (q : Entry)
    (xs ys : List ℕ) (e : xs = q.val :: ys)
    (hx : ∀ p ∈ xs, p.Prime) (hy : ∀ p ∈ ys, p.Prime) :
    consumeWith b k B f w xs hx = consumeOne b k B f q (consumeWith b k B f w ys hy) := by
  subst xs
  rfl

/-- The next array cell extends the consumed suffix on the left. -/
theorem atCut_step (b k B : ℕ) (f : WorkingOracle W) (w : W)
    (qs : List ℕ) (h : ∀ q ∈ qs, q.Prime) (ht : qs.length = t) (i : ℕ) (hi : i < t) :
    (atCut b k B t f w qs h i).1 =
      consumeOne b k B f (fetch (pack b t qs h).data i) (atCut b k B t f w qs h (i+1)).1 := by
  have hj : i < qs.length := hi.trans_eq ht.symm
  have hd := (pack_spec b qs h ht.le).1
  have e : qs.drop i = (fetch (pack b t qs h).data i).val :: qs.drop (i+1) := by
    rw [(fetch_eq hd i hj).2,List.drop_eq_getElem_cons hj]
  rw [atCut_eq b k B t f w qs h ht i hi.le,atCut_eq b k B t f w qs h ht (i+1) hi]
  exact peel b k B f w (fetch (pack b t qs h).data i) (qs.drop i) (qs.drop (i+1)) e
    (fun p hp => h p (List.mem_of_mem_drop hp)) (fun p hp => h p (List.mem_of_mem_drop hp))

def fitsCuts (b k B t : ℕ) (f : WorkingOracle W) (w : W)
    (qs : List ℕ) (h : ∀ q ∈ qs, q.Prime) : Prop :=
  ∀ i ≤ t, FitsLive k (atCut b k B t f w qs h i).1

/-- This is a proof-side description of the live fields, not a
procedure for preparing them by rerunning earlier queries. -/
def liveAt (b k B t : ℕ) (f : WorkingOracle W) (w : W)
    (qs : List ℕ) (h : ∀ q ∈ qs, q.Prime) (i : ℕ) :=
  projectLive k (narrow (cursorWidth t) i) (atCut b k B t f w qs h i).1

theorem liveAt_fields (hf : fitsCuts b k B t f w qs h) (i : ℕ) (hi : i ≤ t) :
    let s := liveAt b k B t f w qs h i
    let z := (atCut b k B t f w qs h i).1
    s.pos.val = i ∧ s.modulus.val = z.1.1.modulus ∧
      s.value.val = z.1.1.value ∧ s.work = z.2 := by
  have ht : t < 2^cursorWidth t := Nat.le_pow_clog (by decide : 1 < 2) (t+1)
  exact ⟨narrow_ok _ _ (hi.trans_lt ht),narrow_ok _ _ (hf i hi).1,
    narrow_ok _ _ (hf i hi).2,rfl⟩

theorem liveAt_start (b k B : ℕ) (f : WorkingOracle W) (w : W)
    (qs : List ℕ) (h : ∀ q ∈ qs, q.Prime) (ht : qs.length = t) :
    liveAt b k B t f w qs h t = startLive k (pack b t qs h).pos w := by
  have hp := (pack_spec b qs h ht.le).2.2.1
  have hu : t < 2^cursorWidth t := Nat.le_pow_clog (by decide : 1 < 2) (t+1)
  have he : (pack b t qs h).pos = narrow (cursorWidth t) t :=
    Fin.ext ((hp.trans ht).trans (narrow_ok _ _ hu).symm)
  rw [he]
  simp only [liveAt,atCut,Nat.sub_self,drain,projectLive,initial,startLive]

theorem tick_liveAt (ht : qs.length = t) (hf : fitsCuts b k B t f w qs h)
    (i : ℕ) (hi : i < t) :
    tick b B (unpriced f) (pack b t qs h).data (liveAt b k B t f w qs h (i+1)) =
      some (liveAt b k B t f w qs h i) := by
  rw [tick_succ _ _ _ _ _ i (liveAt_fields hf (i+1) hi).1]
  unfold liveAt
  rw [updateLive_eq _ _ _ _ _ _ _ (hf (i+1) hi),atCut_step b k B f w qs h ht i hi]

/-- Restarting with the live fields at any cut gives the very same
final workspace as running without interruption. -/
theorem resume_liveAt (ht : qs.length = t) (hf : fitsCuts b k B t f w qs h)
    (i : ℕ) (hi : i ≤ t) :
    runLive b B (unpriced f) (pack b t qs h).data (liveAt b k B t f w qs h i) =
      liveAt b k B t f w qs h 0 := by
  induction i with
  | zero => exact runLive_stop (tick_zero _ _ _ _ _ (liveAt_fields hf 0 hi).1)
  | succ i ih =>
    exact (runLive_next (tick_liveAt ht hf i hi)).trans (ih (Nat.le_of_lt hi))

def sweepLive (b k B t : ℕ) (ask : Query W) (w : W)
    (qs : List ℕ) (h : ∀ q ∈ qs, q.Prime) :=
  let a := packLive t qs h
  runLive b B ask a.1 (startLive k a.2 w)

theorem sweepLive_run (b k B t : ℕ) (ask : Query W) (w : W)
    (qs : List ℕ) (h : ∀ q ∈ qs, q.Prime) :
    sweepLive b k B t ask w qs h =
      runLive b B ask (pack b t qs h).data (startLive k (pack b t qs h).pos w) := by
  rw [sweepLive,packLive_eq b]

/-- All three words and the workspace agree with the charged loop.
The reverse transport charge includes the final unsuccessful test. -/
theorem sweepLive_spec (ht : qs.length = t) (hf : fitsCuts b k B t f w qs h) :
    let s := sweepLive b k B t (unpriced f) w qs h
    let z := sweep b k B t f w qs h
    s.pos.val = 0 ∧ s.modulus.val = z.1.1.1.modulus ∧ s.value.val = z.1.1.1.value ∧
      s.work = z.1.2 ∧ z.2 = fee b t := by
  have he : sweepLive b k B t (unpriced f) w qs h = liveAt b k B t f w qs h 0 := by
    rw [sweepLive_run,← liveAt_start b k B f w qs h ht]
    exact resume_liveAt ht hf t le_rfl
  have es := sweep_eq b k B t f w qs h ht
  have ea : (sweep b k B t f w qs h).1 = (atCut b k B t f w qs h 0).1 :=
    (congrArg Prod.fst es).trans
      (congrArg Prod.fst (atCut_eq b k B t f w qs h ht 0 (Nat.zero_le t))).symm
  obtain ⟨hp,hm,hx,hw⟩ := liveAt_fields hf 0 (Nat.zero_le t)
  dsimp only
  rw [he,ea]
  exact ⟨hp,hm,hx,hw,congrArg Prod.snd es⟩

end DyadicRank.Radix.PrimeTape
