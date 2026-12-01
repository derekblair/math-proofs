import Std

namespace MedianQueue

/-- An outside branch has actual order, an unrooted seat bound, and an
offset from the relevant side of the central interval. -/
structure Job where
  size : Nat
  seats : Nat
  depth : Nat
  seats_ge_size : size ≤ seats

def tail (j : Job) : Int :=
  2 * ((j.seats : Int) - (j.size : Int)) + (j.depth : Int)

/-- p is the consumed prefix including the current job. -/
def requirement (p : Int) (j : Job) : Int := 2*p + tail j - 1

def mass : List Job → Int
  | [] => 0
  | j :: js => (j.size : Int) + mass js

/-- p is the consumed count before the first job in this list. -/
def Fits (p W : Int) : List Job → Prop
  | [] => True
  | j :: js =>
    requirement (p + (j.size : Int)) j ≤ W ∧ Fits (p + (j.size : Int)) W js

theorem fits_append (pre post : List Job) (p W : Int) :
    Fits p W (pre ++ post) ↔ Fits p W pre ∧ Fits (p + mass pre) W post := by
  induction pre generalizing p with
  | nil => simp [Fits, mass]
  | cons j js ih =>
    simp only [List.cons_append, Fits, mass, ih, Int.add_assoc, and_assoc]

theorem fits_mono (jobs : List Job) {p W W' : Int} (h : Fits p W jobs) (hle : W ≤ W') :
    Fits p W' jobs := by
  induction jobs generalizing p with
  | nil => exact True.intro
  | cons j js ih =>
    exact ⟨Int.le_trans h.1 hle, ih h.2⟩

theorem fits_shift (jobs : List Job) (p W z : Int) :
    Fits (p+z) (W+2*z) jobs ↔ Fits p W jobs := by
  induction jobs generalizing p with
  | nil => rfl
  | cons j js ih =>
    change
      (requirement (p+z+(j.size : Int)) j ≤ W+2*z ∧
        Fits (p+z+(j.size : Int)) (W+2*z) js) ↔
      (requirement (p+(j.size : Int)) j ≤ W ∧
        Fits (p+(j.size : Int)) W js)
    have h := ih (p+(j.size : Int))
    have pe : p+z+(j.size : Int) = (p+(j.size : Int))+z := by omega
    rw [pe, h]
    have hr : requirement (p+(j.size : Int)+z) j ≤ W+2*z ↔
        requirement (p+(j.size : Int)) j ≤ W := by
      unfold requirement
      omega
    rw [hr]

def singleton (d : Nat) : Job := ⟨1,1,d, by decide⟩

@[simp] theorem singleton_tail (d : Nat) : tail (singleton d) = (d : Int) := by
  simp [tail, singleton]

theorem offset_le_tail (j : Job) : (j.depth : Int) ≤ tail j := by
  have h := j.seats_ge_size
  unfold tail
  omega

/-- Stable insertion: the original list order is unchanged, and the new
one-seat singleton placed immediately after a dominating-tail job costs
at most two exterior positions. -/
theorem fits_insert_singleton_after_tail
    (pre post : List Job) (anchor : Job) (p W : Int) (d : Nat)
    (hd : (d : Int) ≤ tail anchor)
    (h : Fits p W (pre ++ anchor :: post)) :
    Fits p (W+2) (pre ++ anchor :: singleton d :: post) := by
  obtain ⟨hPre,hRest⟩ := (fits_append pre (anchor :: post) p W).mp h
  apply (fits_append pre (anchor :: singleton d :: post) p (W+2)).mpr
  refine ⟨fits_mono pre hPre (by omega), ?_⟩
  change requirement (p + mass pre + (anchor.size : Int)) anchor ≤ W ∧
    Fits (p + mass pre + (anchor.size : Int)) W post at hRest
  change requirement (p + mass pre + (anchor.size : Int)) anchor ≤ W+2 ∧
    requirement (p + mass pre + (anchor.size : Int) + 1) (singleton d) ≤ W+2 ∧
    Fits (p + mass pre + (anchor.size : Int) + 1) (W+2) post
  refine ⟨Int.le_trans hRest.1 (by omega), ?_, ?_⟩
  · have hAnchor := hRest.1
    unfold requirement at hAnchor ⊢
    rw [singleton_tail]
    omega
  · exact (fits_shift post (p + mass pre + (anchor.size : Int)) W 1).mpr hRest.2

theorem fits_insert_singleton_after_offset
    (pre post : List Job) (anchor : Job) (p W : Int) (d : Nat)
    (hd : d ≤ anchor.depth)
    (h : Fits p W (pre ++ anchor :: post)) :
    Fits p (W+2) (pre ++ anchor :: singleton d :: post) := by
  have hdi : (d : Int) ≤ (anchor.depth : Int) := by omega
  exact fits_insert_singleton_after_tail pre post anchor p W d
    (Int.le_trans hdi (offset_le_tail anchor)) h

/-- An adjacent inversion in the nonincreasing-tail order can be swapped
without increasing required width. -/
theorem fits_swap_adjacent
    (pre post : List Job) (a b : Job) (p W : Int)
    (hab : tail a ≤ tail b)
    (h : Fits p W (pre ++ a :: b :: post)) :
    Fits p W (pre ++ b :: a :: post) := by
  obtain ⟨hPre,hRest⟩ := (fits_append pre (a :: b :: post) p W).mp h
  apply (fits_append pre (b :: a :: post) p W).mpr
  refine ⟨hPre, ?_⟩
  let x := p + mass pre
  change requirement (x+(a.size : Int)) a ≤ W ∧
    requirement (x+(a.size : Int)+(b.size : Int)) b ≤ W ∧
    Fits (x+(a.size : Int)+(b.size : Int)) W post at hRest
  change requirement (x+(b.size : Int)) b ≤ W ∧
    requirement (x+(b.size : Int)+(a.size : Int)) a ≤ W ∧
    Fits (x+(b.size : Int)+(a.size : Int)) W post
  have hBig := hRest.2.1
  refine ⟨?_, ?_, ?_⟩
  · unfold requirement at *
    omega
  · unfold requirement at *
    omega
  · have he : x+(b.size : Int)+(a.size : Int) = x+(a.size : Int)+(b.size : Int) := by omega
    simpa only [he] using hRest.2.2

/-- The geometric supply inequality, where (W+d+1)/2 is the ceiling. -/
theorem supply_iff_requirement (p W : Int) (j : Job) :
    (j.seats : Int) ≤ (W+(j.depth : Int)+1)/2 - (j.depth : Int) - (p-(j.size : Int)) ↔
      requirement p j ≤ W := by
  unfold requirement tail
  omega

def peak (p : Int) : List Job → Int
  | [] => 0
  | j :: js => max (requirement (p+(j.size : Int)) j) (peak (p+(j.size : Int)) js)

theorem peak_le_iff (jobs : List Job) (p W : Int) :
    peak p jobs ≤ W ↔ 0 ≤ W ∧ Fits p W jobs := by
  induction jobs generalizing p with
  | nil => simp [peak, Fits]
  | cons j js ih =>
    simp only [peak, Int.max_le, Fits, ih, and_assoc, and_left_comm, and_comm]

theorem peak_insert_singleton_after_offset
    (pre post : List Job) (anchor : Job) (p : Int) (d : Nat)
    (hd : d ≤ anchor.depth) :
    peak p (pre ++ anchor :: singleton d :: post) ≤
      peak p (pre ++ anchor :: post) + 2 := by
  let W := peak p (pre ++ anchor :: post)
  have h : 0 ≤ W ∧ Fits p W (pre ++ anchor :: post) :=
    (peak_le_iff _ _ _).mp (by omega)
  exact (peak_le_iff _ _ _).mpr
    ⟨by omega, fits_insert_singleton_after_offset pre post anchor p W d hd h.2⟩

#print axioms fits_append
#print axioms fits_shift
#print axioms fits_insert_singleton_after_tail
#print axioms fits_insert_singleton_after_offset
#print axioms fits_swap_adjacent
#print axioms supply_iff_requirement
#print axioms peak_insert_singleton_after_offset


/-- Several independent inserted singletons may be placed after the same
anchor in a prescribed order, for at most two positions each. -/
theorem fits_insert_singletons_after_tail
    (pre post : List Job) (anchor : Job) (p W : Int) (ds : List Nat)
    (hd : ∀ d ∈ ds, (d : Int) ≤ tail anchor)
    (h : Fits p W (pre ++ anchor :: post)) :
    Fits p (W+2*(ds.length : Int)) (pre ++ anchor :: (ds.map singleton ++ post)) := by
  induction ds with
  | nil => simpa using h
  | cons d ds ih =>
    have hRest := ih (fun d hd' => hd d (by simp [hd']))
    have hIns := fits_insert_singleton_after_tail pre (ds.map singleton ++ post)
      anchor p (W+2*(ds.length : Int)) d (hd d (by simp)) hRest
    have he : W+2*(ds.length : Int)+2 = W+2*((d :: ds).length : Int) := by
      simp only [List.length_cons]
      omega
    rw [he] at hIns
    exact hIns

theorem small_sharp : peak 0 [singleton 0, singleton 0] = peak 0 [singleton 0] + 2 := by
  decide +kernel

theorem need_a_dominating_anchor :
    peak 0 [singleton 0] + 2 < peak 0 [singleton 0, singleton 3] := by
  decide +kernel

#print axioms fits_insert_singletons_after_tail
#print axioms small_sharp
#print axioms need_a_dominating_anchor

end MedianQueue
