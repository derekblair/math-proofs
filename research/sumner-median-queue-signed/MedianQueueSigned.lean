import MedianQueueReplacement

namespace MedianQueue.Signed

structure Job where
  size : Nat
  seats : Nat
  depth : Int
  seats_ge_size : size ≤ seats

def tail (j : Job) : Int := 2*((j.seats : Int)-(j.size : Int))+j.depth

def requirement (p : Int) (j : Job) : Int := 2*p+tail j-1

def Fits (p W : Int) : List Job → Prop
  | [] => True
  | j :: js => requirement (p+(j.size : Int)) j ≤ W ∧ Fits (p+(j.size : Int)) W js

def normalize (C : Int) (j : Job) : MedianQueue.Job :=
  ⟨j.size,j.seats,(j.depth+C).toNat,j.seats_ge_size⟩

theorem normalize_tail (C : Int) (j : Job) (h : 0 ≤ j.depth+C) :
    MedianQueue.tail (normalize C j) = tail j+C := by
  simp only [MedianQueue.tail, tail, normalize, Int.toNat_of_nonneg h]
  omega

/-- A common signed-offset shift preserves every deadline exactly. -/
theorem fits_normalize_iff (C p W : Int) (jobs : List Job)
    (hc : ∀ j ∈ jobs, 0 ≤ j.depth+C) :
    MedianQueue.Fits p (W+C) (jobs.map (normalize C)) ↔ Fits p W jobs := by
  induction jobs generalizing p with
  | nil => rfl
  | cons j js ih =>
    have hj := hc j (by simp)
    have hjs : ∀ k ∈ js, 0 ≤ k.depth+C := fun k hk => hc k (by simp [hk])
    change
      (MedianQueue.requirement (p+(j.size : Int)) (normalize C j) ≤ W+C ∧
        MedianQueue.Fits (p+(j.size : Int)) (W+C) (js.map (normalize C))) ↔
      (requirement (p+(j.size : Int)) j ≤ W ∧ Fits (p+(j.size : Int)) W js)
    rw [ih (p+(j.size : Int)) hjs]
    have hr : MedianQueue.requirement (p+(j.size : Int)) (normalize C j) ≤ W+C ↔
        requirement (p+(j.size : Int)) j ≤ W := by
      unfold MedianQueue.requirement requirement
      rw [normalize_tail C j hj]
      omega
    rw [hr]

/-- The same common shift works before and after replacement, with no change
to the increment 2*delta. Correctness does not require W to be nonnegative. -/
theorem fits_replace_le_tail
    (pre post : List Job) (old fresh : Job) (p W C : Int) (delta : Nat)
    (hs : fresh.size = old.size+delta) (ht : tail fresh ≤ tail old)
    (hOld : ∀ j ∈ pre ++ old :: post, 0 ≤ j.depth+C)
    (hFresh : ∀ j ∈ pre ++ fresh :: post, 0 ≤ j.depth+C)
    (h : Fits p W (pre ++ old :: post)) :
    Fits p (W+2*(delta : Int)) (pre ++ fresh :: post) := by
  have h1 := (fits_normalize_iff C p W (pre ++ old :: post) hOld).mpr h
  rw [List.map_append, List.map_cons] at h1
  have ht' : MedianQueue.tail (normalize C fresh) ≤ MedianQueue.tail (normalize C old) := by
    rw [normalize_tail _ _ (hFresh fresh (by simp)), normalize_tail _ _ (hOld old (by simp))]
    omega
  have h2 := MedianQueue.fits_replace_le_tail (pre.map (normalize C)) (post.map (normalize C))
    (normalize C old) (normalize C fresh) p (W+C) delta hs ht' h1
  have he : W+C+2*(delta : Int) = (W+2*(delta : Int))+C := by omega
  rw [he, ← List.map_cons, ← List.map_append] at h2
  exact (fits_normalize_iff C p (W+2*(delta : Int)) (pre ++ fresh :: post) hFresh).mp h2

/-- A finite list always has a single offset shift large enough. -/
theorem exists_common_shift (jobs : List Job) :
    ∃ C : Int, 0 ≤ C ∧ ∀ j ∈ jobs, 0 ≤ j.depth+C := by
  induction jobs with
  | nil => exact ⟨0, by decide, by simp⟩
  | cons j js ih =>
    obtain ⟨C,hC,hjs⟩ := ih
    refine ⟨max C (-j.depth), ?_, ?_⟩
    · exact Int.le_trans hC (Int.le_max_left ..)
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · have h := Int.le_max_right C (-k.depth)
        omega
      · have h := hjs k hk
        have hC' := Int.le_max_left C (-j.depth)
        omega

/-- Signed replacement, with the common shift inferred rather than supplied. -/
theorem fits_replace
    (pre post : List Job) (old fresh : Job) (p W : Int) (delta : Nat)
    (hs : fresh.size = old.size+delta) (ht : tail fresh ≤ tail old)
    (h : Fits p W (pre ++ old :: post)) :
    Fits p (W+2*(delta : Int)) (pre ++ fresh :: post) := by
  obtain ⟨C,_,hC⟩ := exists_common_shift ((pre ++ old :: post) ++ (pre ++ fresh :: post))
  exact fits_replace_le_tail pre post old fresh p W C delta hs ht
    (fun j hj => hC j (List.mem_append_left _ hj))
    (fun j hj => hC j (List.mem_append_right _ hj)) h

def singleton (d : Int) : Job := ⟨1,1,d,by decide⟩

/-- The signed ceiling formula is valid even at a negative site offset. -/
theorem supply_iff_requirement (p W : Int) (j : Job) :
    (j.seats : Int) ≤ (W+j.depth+1)/2-j.depth-(p-(j.size : Int)) ↔
      requirement p j ≤ W := by
  unfold requirement tail
  omega

theorem fits_replace_singleton_by_tight
    (pre post : List Job) (j : Job) (p W d : Int)
    (hb : 1 ≤ j.size) (hu : j.seats = j.size) (hd : j.depth = d)
    (h : Fits p W (pre ++ singleton d :: post)) :
    Fits p (W+2*((j.size-1 : Nat) : Int)) (pre ++ j :: post) := by
  apply fits_replace pre post (singleton d) j p W (j.size-1) _ _ h
  · change j.size = 1+(j.size-1)
    omega
  · simp [tail, singleton, hu, hd]

#print axioms supply_iff_requirement
#print axioms fits_replace_singleton_by_tight
#print axioms normalize_tail
#print axioms fits_normalize_iff
#print axioms fits_replace_le_tail
#print axioms exists_common_shift
#print axioms fits_replace

end MedianQueue.Signed
