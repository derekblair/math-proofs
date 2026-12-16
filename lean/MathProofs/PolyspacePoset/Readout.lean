import MathProofs.PolyspacePoset.OuterScan

/-! Output bit scan and the concrete input interface. No conversion
from a general list to a finite set is run on the input. The lengths
used to allocate arrays come from the input enumeration itself. -/

namespace PolyspacePoset.Serial
open Machine Finset

variable {n : ℕ}

def hasOne : ℕ → ℕ → Bool
  | 0, _ => false
  | d+1,x => decide (x%2 = 1) || hasOne d (x/2)

theorem hasOne_spec {d x : ℕ} (h : x < 2^d) : hasOne d x = true ↔ 0 < x := by
  induction d generalizing x with
  | zero => simp only [pow_zero] at h; simp [hasOne]; omega
  | succ d ih =>
    rw [pow_succ] at h
    have h' := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr h
    rw [hasOne,Bool.or_eq_true,decide_eq_true_eq,ih h']
    omega

def occupiedBit (t : File n ℕ) (j : ℕ) :=
  hasOne (digits n) (locate natural t j).out.val

def firstBin (t : File n ℕ) := ((List.range (n+1)).find? (occupiedBit t)).getD 0

theorem occupiedBit_iff (t : File n ℕ) (j : ℕ) :
    j ∈ indices (n := n) t ↔ j ∈ List.range (n+1) ∧ occupiedBit t j = true := by
  have eq : (locate natural t j).out = (fetch (n := n) t j).out := (locate_sim ..).1
  simp only [indices,mem_filter,mem_range,List.mem_range,occupiedBit,eq,
    hasOne_spec (d := digits n) (ZMod.val_lt (fetch (n := n) t j).out),gt_iff_lt]

theorem firstBin_eq (t : File n ℕ) : firstBin t = least (n := n) t := by
  unfold firstBin least
  cases h : (List.range (n+1)).find? (occupiedBit t) with
  | none =>
    have hn : ¬ (indices (n := n) t).Nonempty := by
      rintro ⟨j,hj⟩
      obtain ⟨mem,pos⟩ := (occupiedBit_iff t j).mp hj
      exact List.find?_eq_none.mp h j mem pos
    rw [dite_eq_right hn]; rfl
  | some k =>
    have hk := (occupiedBit_iff t k).mpr ⟨List.mem_of_find?_eq_some h,List.find?_some h⟩
    have hn : (indices (n := n) t).Nonempty := ⟨k,hk⟩
    rw [dite_eq_left hn]
    apply le_antisymm _ (min'_le _ k hk)
    apply le_min'
    intro j hj
    obtain ⟨mem,pos⟩ := (occupiedBit_iff t j).mp hj
    obtain ⟨_,a,b,e,none⟩ := List.find?_eq_some_iff_append.mp h
    have ord := List.pairwise_le_range (n := n+1)
    rw [e] at ord mem
    rcases List.mem_append.mp mem with m|m
    · have bad := none j m
      simp [pos] at bad
    rcases List.mem_cons.mp m with rfl|m
    · exact le_rfl
    exact (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ m

def readout (t : File n ℕ) : Run (ℕ × ℕ) :=
  let s := total (List.range (n+1)) (locate natural t)
  ⟨(s.out.val,firstBin t),.keep s.log (.keep s.log (.strip (control n)))⟩

theorem readout_sim (t : File n ℕ) :
    Tracks n (readout t) (finish (n := n) t) := by
  have h : Tracks n (total (List.range (n+1)) (locate natural t))
      (reduce (range (n+1)) (fetch t)) :=
    total_sim (enumerate_range _) (fun _ _ => locate_sim ..)
  exact ⟨Prod.ext (congrArg ZMod.val h.1) (firstBin_eq t),
    h.2.keep (h.2.keep (.strip (control_le n)))⟩

def solve [PartialOrder α] [DecidableLT α] (c : Compare α) (xs : List α) :=
  save xs.length (allBins xs.length c xs) readout

theorem solve_sim [DecidableEq α] [PartialOrder α] [DecidableLT α] (c : Compare α)
    {xs : List α} (hn : xs.Nodup) : Tracks xs.length (solve c xs) (run xs) := by
  unfold solve run
  rw [← List.toFinset_card_of_nodup hn]
  apply save_sim (bins_sim c hn)
  exact readout_sim _

def labels (p : Machine.Matrix n) : Compare (Point p) where
  check a b := same a.index.val b.index.val
  spec a b := by
    rw [same_iff]
    exact ⟨fun h => by cases a; cases b; exact congrArg Point.mk (Fin.ext h),
      fun h => by rw [h]⟩

/-- Include the input array and the two output registers. -/
def execute (p : Machine.Matrix n) : Run (ℕ × ℕ) :=
  let r := solve (labels p) (numbered p)
  ⟨r.out,.keep (.strip (control n)) r.log⟩

theorem numbered_sim (p : Machine.Matrix n) :
    Tracks n (solve (labels p) (numbered p)) (run (numbered p)) := by
  have h := solve_sim (labels p) (numbered_nodup p)
  rwa [← List.toFinset_card_of_nodup (numbered_nodup p),numbered_card] at h

end PolyspacePoset.Serial
