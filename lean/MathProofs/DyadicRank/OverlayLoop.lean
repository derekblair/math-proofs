import MathProofs.DyadicRank.OverlayTick

/-! A carry-controlled reverse loop. The execution relation counts
routing separately from the query and CRT arithmetic. The tail loop
has no counter for charges or for the number of remaining primes. -/
noncomputable section
namespace DyadicRank.Radix.PrimeTape.Overlay
open Arena Cache.Slots.Deferred
variable {W : Type} {b k B t : ℕ}

def exitPort (s : PortState W k) := (narrow k s.2.1.val,s.2.2)

def testCost (s : PortState W k) (bits : ℕ) : Meter :=
  ⟨0,(portTest s).2,bits,1,0⟩

/-- Each constructor follows the actual test and operation. At exit
only the low k bits cross the port to the final decoder. -/
inductive Travels (b B : ℕ) (ask : Query W) :
    PortState W k → Word k × W → Meter → Prop
  | stop {s : PortState W k} (ht : (portTest s).1 = false) :
      Travels b B ask s (exitPort s) (testCost s k)
  | more {s : PortState W k} {z : Word k × W} {c : Meter}
      (ht : (portTest s).1 = true) (hp : (portPrime b s).Prime)
      (hd : k - (portStep b B ask s hp).1.1.val < k - s.1.val)
      (tail : Travels b B ask (portStep b B ask s hp).1 z c) :
      Travels b B ask s z ((testCost s 0).plus ((portStep b B ask s hp).2.plus c))

def Guarded (b B : ℕ) (ask : Query W) (s : PortState W k) : Prop :=
  ∃ z c, Travels b B ask s z c

theorem enabled {ask : Query W} {s : PortState W k} (g : Guarded b B ask s)
    (ht : (portTest s).1 = true) :
    (portPrime b s).Prime ∧ ∀ hp : (portPrime b s).Prime,
      k - (portStep b B ask s hp).1.1.val < k - s.1.val ∧
        Guarded b B ask (portStep b B ask s hp).1 := by
  obtain ⟨z,c,h⟩ := g
  cases h with
  | stop he => cases ht.symm.trans he
  | more _ hp hd tail => exact ⟨hp,fun _ => ⟨hd,_,_,tail⟩⟩

def drive (b B : ℕ) (ask : Query W) (s : PortState W k) (g : Guarded b B ask s) : Word k × W :=
  if ht : (portTest s).1 = true then
    drive b B ask (portStep b B ask s (enabled g ht).1).1 ((enabled g ht).2 (enabled g ht).1).2
  else exitPort s
termination_by k - s.1.val
decreasing_by exact ((enabled g ht).2 (enabled g ht).1).1

theorem drive_eq {ask : Query W} {s : PortState W k} {z : Word k × W} {c : Meter}
    (h : Travels b B ask s z c) (g : Guarded b B ask s) : drive b B ask s g = z := by
  revert g
  induction h with
  | stop ht =>
    intro g
    rw [drive]
    split
    · rename_i he
      cases he.symm.trans ht
    · rfl
  | more ht hp hd tail ih =>
    intro g
    rw [drive]
    split
    · exact ih ⟨_,_,tail⟩
    · rename_i he
      exact False.elim (he ht)

def remaining (k i : ℕ) : Meter :=
  ⟨6*(2*k*cursorWidth k)*i,4*(2*k)*i+cursorWidth k*(2*i+1),
    2*(2*k)*i+k,i+1,2*(2*k)*i⟩

def routeCost (k t : ℕ) : Meter :=
  ⟨2*k*cursorWidth k*(6*t+2),2*k*(4*t+2)+cursorWidth k*(3*t+1),
    2*k*(4*t+2)+k,2*t+2,2*(2*k)*t⟩

theorem totalCost_eq (k t : ℕ) : (entryCost k t).plus (remaining k t) = routeCost k t := by
  unfold entryCost remaining routeCost Meter.plus
  congr 1 <;> ring

variable {f : WorkingOracle W} {w : W} {qs : List ℕ} {h : ∀ q ∈ qs, q.Prime}

theorem exitPort_eq (e : Layout b k B t f w qs h) :
    let v := liveAt b k B t f w qs h 0
    exitPort (portAt b k B t f w qs h 0) = (v.value,v.work) := by
  let p := (imageAt b k B t f w qs h 0).1
  have hh := (image_ports e 0 (Nat.zero_le _)).1
  have hx := congrArg (fun z : (ℕ × ℕ × ℕ) × ℕ × ℕ => z.1.1) hh
  change (Barrel.cut (2*k) (boundary b k 0) p.val).1.1 =
    (liveAt b k B t f w qs h 0).value.val at hx
  simp only [Barrel.cut_spec (boundary b k 0) p.isLt,boundary_val,room,
    mul_zero,Nat.sub_zero] at hx
  exact Prod.ext (Fin.ext hx) rfl

theorem travel_from (e : Layout b k B t f w qs h) (i : ℕ) (hi : i ≤ t) :
    let v := liveAt b k B t f w qs h 0
    Travels b B (unpriced f) (portAt b k B t f w qs h i) (v.value,v.work) (remaining k i) := by
  intro v
  induction i with
  | zero =>
    have ht := portTest_eq e 0 hi
    have he : (portTest (portAt b k B t f w qs h 0)).1 = false := congrArg Prod.fst ht
    have hc : testCost (portAt b k B t f w qs h 0) k = remaining k 0 := by
      simp [testCost,ht,remaining]
    unfold v
    rw [← hc,← exitPort_eq e]
    exact Travels.stop he
  | succ i ih =>
    let s := portAt b k B t f w qs h (i+1)
    have ht : portTest s = (true,cursorWidth k) := by
      simpa only [decide_eq_true (Nat.succ_pos i)] using portTest_eq e (i+1) hi
    have hp : (portPrime b s).Prime := by
      unfold s
      rw [portPrime_eq e i hi]
      exact (fetch (pack b t qs h).data i).property
    have hu : portStep b B (unpriced f) s hp = (portAt b k B t f w qs h i,stepCost k) :=
      portStep_eq e i hi hp
    have hd : k - (portStep b B (unpriced f) s hp).1.1.val < k - s.1.val := by
      have hl : (boundary b k (i+1)).val < k := by
        have he := congrArg Prod.fst ht
        have hw : k < 2^cursorWidth k := Nat.le_pow_clog (by decide : 1 < 2) (k+1)
        simpa only [s,portTest,portAt,before_spec,narrow_ok _ _ hw,decide_eq_true_eq] using he
      have hb : 0 < b := by
        by_contra! hz
        simp [boundary_val,room,show b = 0 by omega] at hl
      have hg := grow ((Nat.mul_le_mul_left b hi).trans e.space)
      rw [boundary_val] at hl
      rw [hu]
      simp only [s,portAt,boundary_val]
      omega
    have hc : remaining k (i+1) =
        (testCost s 0).plus ((portStep b B (unpriced f) s hp).2.plus (remaining k i)) := by
      simp only [hu,testCost,ht,Meter.plus,stepCost,remaining]
      congr 1 <;> ring
    rw [hc]
    refine Travels.more (congrArg Prod.fst ht) hp hd ?_
    rw [hu]
    exact ih (Nat.le_of_lt hi)

theorem travel_full (e : Layout b k B t f w qs h) (hk : 0 < k) :
    let r := beginPort b k w qs
    let v := sweepLive b k B t (unpriced f) w qs h
    Travels b B (unpriced f) r.1 (v.value,v.work) (remaining k t) ∧
      r.2.plus (remaining k t) = routeCost k t := by
  have he : sweepLive b k B t (unpriced f) w qs h = liveAt b k B t f w qs h 0 := by
    rw [sweepLive_run,← liveAt_start b k B f w qs h e.length]
    exact resume_liveAt e.length e.fits t le_rfl
  simp only [beginPort_eq e hk,he]
  exact ⟨travel_from e t le_rfl,totalCost_eq k t⟩

end DyadicRank.Radix.PrimeTape.Overlay
