import MathProofs.DyadicRank.ShiftDrain

/-! Simulate the charged array at every cut. No counter is stored
and the workspace updates need not commute. -/
noncomputable section
namespace DyadicRank.Radix.PrimeTape.Shift
open Arena
variable {W : Type} {b k B t : ℕ} {f : WorkingOracle W} {w : W}
    {qs : List ℕ} {h : ∀ q ∈ qs, q.Prime}

def registersAt (b k B t : ℕ) (f : WorkingOracle W) (w : W) (qs : List ℕ)
    (h : ∀ q ∈ qs, q.Prime) (i : ℕ) :=
  projectLive k (narrow 0 0) (atCut b k B t f w qs h i).1

theorem registers_start (b k B : ℕ) (f : WorkingOracle W) (w : W) (qs : List ℕ)
    (h : ∀ q ∈ qs, q.Prime) (ht : qs.length = t) :
    registersAt b k B t f w qs h t = startLive k (narrow 0 0) w := by
  subst t
  simp only [registersAt,atCut,Nat.sub_self,drain,projectLive,initial,startLive]

theorem registers_step (ht : qs.length = t) (hf : fitsCuts b k B t f w qs h)
    (i : ℕ) (hi : i < t) :
    updateLive b B (unpriced f) (fetch (pack b t qs h).data i) (narrow 0 0)
      (registersAt b k B t f w qs h (i+1)) = registersAt b k B t f w qs h i := by
  unfold registersAt
  rw [updateLive_eq _ _ _ _ _ _ _ (hf (i+1) hi),atCut_step b k B f w qs h ht i hi]

theorem resume_prefix (ht : qs.length = t) (hb : ∀ q ∈ qs, q ≤ 2^b)
    (hf : fitsCuts b k B t f w qs h) (i : ℕ) (hi : i ≤ t) :
    ∀ g : ReadyBank b k (atPrefix b (b*t) qs i),
      drainBank b B (unpriced f) (atPrefix b (b*t) qs i) (registersAt b k B t f w qs h i) g =
        registersAt b k B t f w qs h 0 := by
  induction i with
  | zero =>
    intro g
    exact drain_stop B (unpriced f) _ g (congrArg Prod.fst (empty b (b*t) qs))
  | succ i ih =>
    intro g
    have hj : i < qs.length := (show i < t from hi).trans_eq ht.symm
    obtain ⟨hs,hr,hu,_⟩ := read_succ h hb hj (Nat.mul_le_mul_left b hi)
    have hp : (recover b (atPrefix b (b*t) qs (i+1))).1 = (fetch (pack b t qs h).data i).val :=
      (congrArg Prod.fst hr).trans (fetch_eq (pack_spec b qs h ht.le).1 i hj).2.symm
    have hs' : (sense b (atPrefix b (b*t) qs (i+1))).1 = true := congrArg Prod.fst hs
    have tail := ih (Nat.le_of_lt hi)
    rw [← hu] at tail
    rw [drain_more B (unpriced f) _ g hs' (fetch (pack b t qs h).data i) hp
      (nextCell g hs').2.2,registers_step ht hf i hi]
    exact tail (nextCell g hs').2.2

theorem fill_trace (h : ∀ q ∈ qs, q.Prime) (hb : ∀ q ∈ qs, q ≤ 2^b)
    (ht : qs.length = t) (k : ℕ) (old : Word (b*t)) :
    Trace b k (fill b qs old) (leftUnits b (b*t) k t) := by
  rw [fill_full h hb ht]
  exact trace_prefix h hb k t ht.symm.le le_rfl

def sweepBank (b k B t : ℕ) (ask : Query W) (w : W) (qs : List ℕ)
    (h : ∀ q ∈ qs, q.Prime) (hb : ∀ q ∈ qs, q ≤ 2^b)
    (ht : qs.length = t) (old : Word (b*t)) :=
  drainBank b B ask (fill b qs old) (startLive k (narrow 0 0) w) ⟨_,fill_trace h hb ht k old⟩

theorem sweepBank_eq (ht : qs.length = t) (hb : ∀ q ∈ qs, q ≤ 2^b)
    (hf : fitsCuts b k B t f w qs h) (old : Word (b*t)) :
    sweepBank b k B t (unpriced f) w qs h hb ht old = registersAt b k B t f w qs h 0 := by
  have he := resume_prefix ht hb hf t le_rfl
  rw [← fill_full h hb ht old,registers_start b k B f w qs h ht] at he
  exact he ⟨_,fill_trace h hb ht k old⟩

theorem sweepBank_spec (ht : qs.length = t) (hb : ∀ q ∈ qs, q ≤ 2^b)
    (hf : fitsCuts b k B t f w qs h) (old : Word (b*t)) :
    let s := sweepBank b k B t (unpriced f) w qs h hb ht old
    let z := sweep b k B t f w qs h
    s.modulus.val = z.1.1.1.modulus ∧ s.value.val = z.1.1.1.value ∧ s.work = z.1.2 := by
  obtain ⟨_,hm,hx,hw,_⟩ := sweepLive_spec ht hf
  have he : sweepLive b k B t (unpriced f) w qs h = liveAt b k B t f w qs h 0 := by
    rw [sweepLive_run,← liveAt_start b k B f w qs h ht]
    exact resume_liveAt ht hf t le_rfl
  rw [he] at hm hx hw
  dsimp only
  rw [sweepBank_eq ht hb hf old]
  exact ⟨hm,hx,hw⟩

end DyadicRank.Radix.PrimeTape.Shift
