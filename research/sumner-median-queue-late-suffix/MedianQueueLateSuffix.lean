import MedianQueueSigned

namespace MedianQueue.Signed

def mass : List Job → Nat
  | [] => 0
  | j :: js => j.size + mass js

theorem fits_append (pre post : List Job) (p W : Int) :
    Fits p W (pre ++ post) ↔ Fits p W pre ∧ Fits (p+(mass pre : Int)) W post := by
  induction pre generalizing p with
  | nil => simp [mass, Fits]
  | cons j js ih =>
    have he : ((j.size+mass js : Nat) : Int) = (j.size : Int)+(mass js : Int) := by omega
    simp only [List.cons_append, Fits, mass, ih, he, Int.add_assoc, and_assoc]

/-- Any remote prefix is bounded by the total remote mass plus the offset
allowance. The tail upper bound may include seat overhead. -/
theorem fits_remote_of_tail_le (remote : List Job) (p D : Int)
    (ht : ∀ j ∈ remote, tail j ≤ D) :
    Fits p (2*(p+(mass remote : Int))-1+D) remote := by
  induction remote generalizing p with
  | nil => exact True.intro
  | cons j js ih =>
    have hj := ht j (by simp)
    have hjs := ih (p+(j.size : Int)) (fun k hk => ht k (by simp [hk]))
    change requirement (p+(j.size : Int)) j ≤ 2*(p+((j.size+mass js : Nat) : Int))-1+D ∧
      Fits (p+(j.size : Int)) (2*(p+((j.size+mass js : Nat) : Int))-1+D) js
    refine ⟨?_, ?_⟩
    · unfold requirement
      omega
    · have he : ((j.size+mass js : Nat) : Int) = (j.size : Int)+(mass js : Int) := by omega
      simpa only [he, Int.add_assoc] using hjs

def late (d : Nat) : List Job := List.replicate d (singleton 0)

theorem late_append (d s : Nat) : late (d+s) = late d ++ late s := by
  induction d with
  | zero => simp [late]
  | succ d ih =>
    rw [Nat.succ_add]
    change singleton 0 :: late (d+s) = singleton 0 :: (late d ++ late s)
    rw [ih]

theorem fits_late_succ_iff (k : Nat) (p W : Int) :
    Fits p W (late (k+1)) ↔ 2*(p+((k+1 : Nat) : Int))-1 ≤ W := by
  induction k generalizing p with
  | zero => simp [late, Fits, requirement, singleton, tail]
  | succ k ih =>
    change (requirement (p+1) (singleton 0) ≤ W ∧ Fits (p+1) W (late (k+1))) ↔ _
    rw [ih]
    simp only [requirement, tail, singleton]
    omega

theorem fits_late_iff (d : Nat) (hd : 0 < d) (p W : Int) :
    Fits p W (late d) ↔ 2*(p+(d : Int))-1 ≤ W := by
  cases d with
  | zero => omega
  | succ d => exact fits_late_succ_iff d p W

theorem fits_mono (jobs : List Job) {p W W' : Int}
    (h : Fits p W jobs) (hle : W ≤ W') : Fits p W' jobs := by
  induction jobs generalizing p with
  | nil => exact True.intro
  | cons j js ih => exact ⟨Int.le_trans h.1 hle, ih h.2⟩

def finalDemand (p : Int) (remote : List Job) (d : Nat) : Int :=
  2*(p+(mass remote : Int)+(d : Int))-1

/-- Exact deadline threshold; no restriction on the signed consumed mass
or width. The lower bound on remote offsets is not needed. -/
theorem fits_remote_late_iff (remote : List Job) (p W : Int) (d : Nat)
    (hd : 0<d) (ht : ∀ j ∈ remote, tail j ≤ 2*(d : Int)) :
    Fits p W (remote ++ late d) ↔ finalDemand p remote d ≤ W := by
  rw [fits_append, fits_late_iff d hd]
  constructor
  · intro h
    exact h.2
  · intro h
    have hRemote := fits_remote_of_tail_le remote p (2*(d : Int)) ht
    have hEq : 2*(p+(mass remote : Int))-1+2*(d : Int) =
        finalDemand p remote d := by unfold finalDemand; omega
    rw [hEq] at hRemote
    exact ⟨fits_mono remote hRemote h, h⟩

def peak (p : Int) : List Job → Int
  | [] => 0
  | j :: js => max (requirement (p+(j.size : Int)) j) (peak (p+(j.size : Int)) js)

theorem peak_le_iff (jobs : List Job) (p W : Int) :
    peak p jobs ≤ W ↔ 0≤W ∧ Fits p W jobs := by
  induction jobs generalizing p with
  | nil => simp [peak, Fits]
  | cons j js ih =>
    simp only [peak, Int.max_le, Fits, ih, and_assoc, and_comm]

theorem peak_remote_late (remote : List Job) (p : Int) (d : Nat)
    (hp : 0≤p) (hd : 0<d) (ht : ∀ j ∈ remote, tail j ≤ 2*(d : Int)) :
    peak p (remote ++ late d) = finalDemand p remote d := by
  have hpos : 0 ≤ finalDemand p remote d := by unfold finalDemand; omega
  apply Int.le_antisymm
  · apply (peak_le_iff _ _ _).mpr
    exact ⟨hpos, (fits_remote_late_iff remote p _ d hd ht).mpr (Int.le_refl _)⟩
  · apply (fits_remote_late_iff remote p _ d hd ht).mp
    exact ((peak_le_iff _ _ _).mp (Int.le_refl _)).2

/-- Removing s final same-site units lowers the exact peak by 2*s, not
just its upper bound. The entire remote list still fits the smaller peak. -/
theorem late_suffix_descent (remote : List Job) (p : Int) (d s : Nat)
    (hp : 0≤p) (hd : 0<d) (ht : ∀ j ∈ remote, tail j ≤ 2*(d : Int)) :
    peak p (remote ++ late (d+s)) = peak p (remote ++ late d)+2*(s : Int) ∧
      Fits p (peak p (remote ++ late d)) remote := by
  have hExtra : ∀ j ∈ remote, tail j ≤ 2*((d+s : Nat) : Int) := by
    intro j hj
    have hh := ht j hj
    omega
  have he := peak_remote_late remote p (d+s) hp (by omega) hExtra
  have hd' := peak_remote_late remote p d hp hd ht
  refine ⟨?_, ?_⟩
  · rw [he, hd']
    unfold finalDemand
    omega
  · exact (fits_append remote (late d) p _).mp
      (((peak_le_iff _ _ _).mp (Int.le_refl _)).2) |>.1

/-- Source-format specialization for positive-size jobs that use exactly
their sizes as seat bounds. The positive lower offset condition is allowed,
but the arithmetic only needs the upper bound. -/
theorem late_suffix_descent_tight (remote : List Job) (d s : Nat)
    (hd : 0<d) (ht : ∀ j ∈ remote, j.seats = j.size ∧ j.depth ≤ 2*(d : Int)) :
    peak 0 (remote ++ late (d+s)) = peak 0 (remote ++ late d)+2*(s : Int) ∧
      Fits 0 (peak 0 (remote ++ late d)) remote := by
  apply late_suffix_descent remote 0 d s (by decide) hd
  intro j hj
  obtain ⟨hs, hh⟩ := ht j hj
  simpa only [tail, hs, Int.sub_self, Int.mul_zero, Int.zero_add] using hh

theorem late12 (remote : List Job) (s : Nat)
    (ht : ∀ j ∈ remote, tail j ≤ 24) :
    peak 0 (remote ++ late (12+s)) = 2*(mass remote : Int)+23+2*(s : Int) ∧
      Fits 0 (2*(mass remote : Int)+23) remote := by
  have h := late_suffix_descent remote 0 12 s (by decide) (by decide) ht
  have hh := peak_remote_late remote 0 12 (by decide) (by decide) ht
  rw [hh] at h
  have he : finalDemand 0 remote 12 = 2*(mass remote : Int)+23 := by unfold finalDemand; omega
  rwa [he] at h

theorem late13 (remote : List Job) (s : Nat)
    (ht : ∀ j ∈ remote, tail j ≤ 26) :
    peak 0 (remote ++ late (13+s)) = 2*(mass remote : Int)+25+2*(s : Int) ∧
      Fits 0 (2*(mass remote : Int)+25) remote := by
  have h := late_suffix_descent remote 0 13 s (by decide) (by decide) ht
  have hh := peak_remote_late remote 0 13 (by decide) (by decide) ht
  rw [hh] at h
  have he : finalDemand 0 remote 13 = 2*(mass remote : Int)+25 := by unfold finalDemand; omega
  rwa [he] at h

#print axioms late_append
#print axioms fits_remote_of_tail_le
#print axioms fits_remote_late_iff
#print axioms peak_remote_late
#print axioms late_suffix_descent
#print axioms late_suffix_descent_tight
#print axioms late12
#print axioms late13

end MedianQueue.Signed
