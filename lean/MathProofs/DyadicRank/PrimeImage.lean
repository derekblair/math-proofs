import MathProofs.DyadicRank.PrimeResume

/-! A fixed layout for the reverse controller. From low to high the
fields are the shifted value, the partial product and the address.
The workspace is passed separately and need not be copied. -/
noncomputable section
namespace DyadicRank.Radix.PrimeTape
open Arena Cache.Slots.Deferred
variable {W : Type} {L k b B t : ℕ}

private def concatWord (x : Word L) (y : Word k) : Word (L+k) :=
  narrow (L+k) (y.val + 2^k*x.val)

private def splitWord (L k : ℕ) (z : Word (L+k)) : Word L × Word k :=
  (narrow L (z.val / 2^k),narrow k (z.val % 2^k))

private theorem split_concat (x : Word L) (y : Word k) :
    splitWord L k (concatWord x y) = (x,y) := by
  have he : y.val + 2^k*x.val < 2^(L+k) := by
    rw [Nat.add_comm L k,pow_add]
    calc
      _ < 2^k + 2^k*x.val := Nat.add_lt_add_right y.isLt _
      _ = 2^k*(x.val+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ x.isLt
  have hd := (Nat.div_mod_unique (by positivity : 0 < 2^k)).mpr
    (And.intro (rfl : y.val + 2^k*x.val = y.val + 2^k*x.val) y.isLt)
  rw [splitWord,concatWord,narrow_ok _ _ he,hd.1,hd.2]
  exact Prod.ext (Fin.ext (narrow_ok _ _ x.isLt)) (Fin.ext (narrow_ok _ _ y.isLt))

def checkpoint (s : Live W L k) : Word (L+2*k) × W :=
  (concatWord s.pos (Arena.encode k (s.value.val,s.modulus.val)),s.work)

def reload (L k : ℕ) (p : Word (L+2*k) × W) : Live W L k :=
  let u := splitWord L (2*k) p.1
  let z := Arena.decode k u.2
  ⟨u.1,narrow k z.2,narrow k z.1,p.2⟩

theorem reload_checkpoint (s : Live W L k) : reload L k (checkpoint s) = s := by
  obtain ⟨i,m,x,w⟩ := s
  have hm : narrow k m.val = m := Fin.ext (narrow_ok _ _ m.isLt)
  have hx : narrow k x.val = x := Fin.ext (narrow_ok _ _ x.isLt)
  have he := Arena.decode_encode k (x.val,m.val) x.isLt m.isLt
  simp only [reload,checkpoint,split_concat,he,hm,hx]

/-- A transition on the packed bits. The empty result is the stop signal. -/
def pulse (L k b B : ℕ) (ask : Query W) (a : Array Entry) (p : Word (L+2*k) × W) :=
  (tick b B ask a (reload L k p)).map checkpoint

theorem pulse_checkpoint (b B : ℕ) (ask : Query W) (a : Array Entry) (s : Live W L k) :
    pulse L k b B ask a (checkpoint s) = (tick b B ask a s).map checkpoint := by
  rw [pulse,reload_checkpoint]

variable {f : WorkingOracle W} {w : W} {qs : List ℕ} {h : ∀ q ∈ qs, q.Prime}

theorem pulse_liveAt (ht : qs.length = t) (hf : fitsCuts b k B t f w qs h)
    (i : ℕ) (hi : i < t) :
    pulse (cursorWidth t) k b B (unpriced f) (pack b t qs h).data
      (checkpoint (liveAt b k B t f w qs h (i+1))) =
        some (checkpoint (liveAt b k B t f w qs h i)) := by
  simp only [pulse_checkpoint,tick_liveAt ht hf i hi,Option.map_some]

theorem pulse_exit (hf : fitsCuts b k B t f w qs h) :
    pulse (cursorWidth t) k b B (unpriced f) (pack b t qs h).data
      (checkpoint (liveAt b k B t f w qs h 0)) = none := by
  simp only [pulse_checkpoint,tick_zero b B (unpriced f) (pack b t qs h).data
    (liveAt b k B t f w qs h 0) (liveAt_fields hf 0 (Nat.zero_le t)).1,Option.map_none]

/-- No suffix length, previous charge or return stack to restore. -/
theorem restart_checkpoint (ht : qs.length = t) (hf : fitsCuts b k B t f w qs h)
    (i : ℕ) (hi : i ≤ t) :
    runLive b B (unpriced f) (pack b t qs h).data
      (reload (cursorWidth t) k (checkpoint (liveAt b k B t f w qs h i))) =
        sweepLive b k B t (unpriced f) w qs h := by
  dsimp only [sweepLive]
  rw [reload_checkpoint,← liveAt_start b k B f w qs h ht]
  exact (resume_liveAt ht hf i hi).trans (resume_liveAt ht hf t le_rfl).symm

end DyadicRank.Radix.PrimeTape
