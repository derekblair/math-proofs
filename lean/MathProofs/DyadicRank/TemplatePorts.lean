import MathProofs.DyadicRank.TemplateTraffic

/-! Each loop incurs one checked scan of its job's array. For discovered
jobs the cursor and every image fit in the width for the host size. -/
namespace DyadicRank.Sieve.Pinned.Discovery.Template
open Cache.Slots.Deferred (cursorWidth)
variable {n p : ℕ}

def arrayFee (code : List (Block p)) (js : List (Parcel n)) :=
  loops code * (js.map fun j => scanCost (width j.2) j.2.size).sum

def passFee (code : List (Block p)) (js : List (Parcel n)) :=
  reads code js + arrayFee code js

theorem scan_sum (L : ℕ) (js : List (Parcel n)) :
    (js.map fun j => scanCost L j.2.size).sum =
      js.length*(L+1) + imageTotal js * readRate L := by
  unfold imageTotal
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,List.length_cons,
      Nat.succ_mul js.length (L+1),Nat.add_mul,scanCost]
    omega

theorem arrayFee_eq (code : List (Block p)) (js : List (Parcel n))
    (h : ∀ j ∈ js, j.2.size ≤ n) :
    let L := cursorWidth n
    arrayFee code js = loops code * (js.length*(L+1) + imageTotal js * readRate L) := by
  have he : js.map (fun j => scanCost (width j.2) j.2.size) =
      js.map (fun j => scanCost (cursorWidth n) j.2.size) := by
    refine List.map_congr_left fun j hj => ?_
    rw [width,max_eq_left (h j hj)]
  dsimp only [arrayFee]
  rw [he,scan_sum]

theorem arrayFee_le (code : List (Block p)) (js : List (Parcel n))
    (h : ∀ j ∈ js, j.2.size ≤ n) :
    arrayFee code js ≤ instructions code js * readRate (cursorWidth n) := by
  let L := cursorWidth n
  have hl : L+1 ≤ readRate L := by unfold readRate; omega
  have hu : loops code * jobSpace js ≤ instructions code js := by
    obtain ⟨ha,hb⟩ := loops_le code
    rw [jobSpace,Nat.mul_add,instructions_eq]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hb)
  rw [arrayFee_eq code js h]
  refine le_trans ?_ (Nat.mul_le_mul_right _ hu)
  rw [Nat.mul_assoc,jobSpace,Nat.add_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _)

end DyadicRank.Sieve.Pinned.Discovery.Template

noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery
open Template
open Cache.Slots.Deferred (cursorWidth)
open Route (Input)
variable {n p : ℕ} {js : List (Job n)} {N : Input n}

theorem Covers.buckets_fit (h : Covers N p js) :
    ∀ j ∈ js.map turn, j.2.size ≤ n := by
  intro v hv
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
  have hd := (h.data j hj).1
  simp only [turn,reversePush_size]
  rw [← List.toFinset_card_of_nodup hd]
  simpa only [Fintype.card_fin] using Finset.card_le_univ j.2.toFinset

theorem Covers.passFee_le (h : Covers N p js) :
    passFee (program p) (js.map turn) ≤ (eligible N p).card + 2*steps N p +
      steps N p * readRate (cursorWidth n) := by
  have ha := arrayFee_le (program p) _ h.buckets_fit
  rw [h.instructions] at ha
  exact Nat.add_le_add h.reads_le ha

end DyadicRank.Sieve.Pinned.Discovery
