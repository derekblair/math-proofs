import MedianQueue

namespace MedianQueue

/-- Replacement at a fixed site: only the current and subsequent prefix
masses increase. The new tail may even be smaller. -/
theorem fits_replace_le_tail
    (pre post : List Job) (old fresh : Job) (p W : Int) (delta : Nat)
    (hs : fresh.size = old.size + delta) (ht : tail fresh ≤ tail old)
    (h : Fits p W (pre ++ old :: post)) :
    Fits p (W+2*(delta : Int)) (pre ++ fresh :: post) := by
  obtain ⟨hPre,hRest⟩ := (fits_append pre (old :: post) p W).mp h
  apply (fits_append pre (fresh :: post) p (W+2*(delta : Int))).mpr
  refine ⟨fits_mono pre hPre (by omega), ?_⟩
  let x := p + mass pre
  change requirement (x+(old.size : Int)) old ≤ W ∧
    Fits (x+(old.size : Int)) W post at hRest
  change requirement (x+(fresh.size : Int)) fresh ≤ W+2*(delta : Int) ∧
    Fits (x+(fresh.size : Int)) (W+2*(delta : Int)) post
  have he : x+(fresh.size : Int) = x+(old.size : Int)+(delta : Int) := by omega
  rw [he]
  refine ⟨?_, (fits_shift post (x+(old.size : Int)) W (delta : Int)).mpr hRest.2⟩
  have hOld := hRest.1
  unfold requirement at hOld ⊢
  omega

/-- Exact feasibility after equal-tail replacement. The unchanged prefix
is tested at W, and the affected site's old continuation is tested at
W minus the added width. No nonnegativity of W or p is needed. -/
theorem fits_replace_same_tail_iff
    (pre post : List Job) (old fresh : Job) (p W : Int) (delta : Nat)
    (hs : fresh.size = old.size + delta) (ht : tail fresh = tail old) :
    Fits p W (pre ++ fresh :: post) ↔
      Fits p W pre ∧ Fits (p+mass pre) (W-2*(delta : Int)) (old :: post) := by
  rw [fits_append pre (fresh :: post) p W]
  apply and_congr_right
  intro _
  let x := p + mass pre
  change
    (requirement (x+(fresh.size : Int)) fresh ≤ W ∧ Fits (x+(fresh.size : Int)) W post) ↔
    (requirement (x+(old.size : Int)) old ≤ W-2*(delta : Int) ∧
      Fits (x+(old.size : Int)) (W-2*(delta : Int)) post)
  have he : x+(fresh.size : Int) = x+(old.size : Int)+(delta : Int) := by omega
  have hw : W-2*(delta : Int)+2*(delta : Int) = W := by omega
  have hf := fits_shift post (x+(old.size : Int)) (W-2*(delta : Int)) (delta : Int)
  rw [hw] at hf
  rw [he, hf]
  have hr : requirement (x+(old.size : Int)+(delta : Int)) fresh ≤ W ↔
      requirement (x+(old.size : Int)) old ≤ W-2*(delta : Int) := by
    unfold requirement
    omega
  rw [hr]

def grow (j : Job) (delta : Nat) : Job :=
  ⟨j.size+delta, j.seats+delta, j.depth, by have h := j.seats_ge_size; omega⟩

@[simp] theorem grow_tail (j : Job) (delta : Nat) : tail (grow j delta) = tail j := by
  simp [tail, grow] <;> omega

theorem fits_replace_grow
    (pre post : List Job) (j : Job) (p W : Int) (delta : Nat)
    (h : Fits p W (pre ++ j :: post)) :
    Fits p (W+2*(delta : Int)) (pre ++ grow j delta :: post) :=
  fits_replace_le_tail pre post j (grow j delta) p W delta rfl (by simp) h

/-- At the same actual offset, a b-vertex branch that is b-unavoidable
can occupy the singleton's site for at most 2(b-1) more exterior seats.
The graph-theoretic assertion of unavoidability is not part of this model:
size = seats is the supplied certificate for the queue. -/
theorem fits_replace_singleton_by_tight
    (pre post : List Job) (j : Job) (p W : Int) (d : Nat)
    (hb : 1 ≤ j.size) (hu : j.seats = j.size) (hd : j.depth = d)
    (h : Fits p W (pre ++ singleton d :: post)) :
    Fits p (W+2*((j.size-1 : Nat) : Int)) (pre ++ j :: post) := by
  apply fits_replace_le_tail pre post (singleton d) j p W (j.size-1) _ _ h
  · change j.size = 1+(j.size-1)
    omega
  · rw [singleton_tail]
    simp [tail, hu, hd]

theorem peak_replace_le_tail
    (pre post : List Job) (old fresh : Job) (p : Int) (delta : Nat)
    (hs : fresh.size = old.size + delta) (ht : tail fresh ≤ tail old) :
    peak p (pre ++ fresh :: post) ≤ peak p (pre ++ old :: post)+2*(delta : Int) := by
  let W := peak p (pre ++ old :: post)
  have h : 0 ≤ W ∧ Fits p W (pre ++ old :: post) :=
    (peak_le_iff _ _ _).mp (Int.le_refl W)
  exact (peak_le_iff _ _ _).mpr
    ⟨by omega, fits_replace_le_tail pre post old fresh p W delta hs ht h.2⟩

/-- Best possible uniformly, for every increment and offset. -/
theorem grow_peak_sharp (d delta : Nat) :
    peak 0 [grow (singleton d) delta] =
      peak 0 [singleton d]+2*(delta : Int) := by
  simp only [peak, requirement, grow_tail, singleton_tail, Int.zero_add]
  change max (2*((1+delta : Nat) : Int)+(d : Int)-1) 0 =
    max (2*1+(d : Int)-1) 0 + 2*(delta : Int)
  have hc : ((1+delta : Nat) : Int) = 1+(delta : Int) := by omega
  rw [hc]
  have h : 0 ≤ 2*(1+(delta : Int))+(d : Int)-1 := by omega
  have h' : 0 ≤ 2*1+(d : Int)-1 := by omega
  rw [Int.max_eq_left h, Int.max_eq_left h']
  omega

#print axioms fits_replace_le_tail
#print axioms fits_replace_same_tail_iff
#print axioms fits_replace_grow
#print axioms fits_replace_singleton_by_tight
#print axioms peak_replace_le_tail
#print axioms grow_peak_sharp

end MedianQueue
