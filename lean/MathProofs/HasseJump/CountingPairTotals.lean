import MathProofs.HasseJump.CountingPairTable

/-! # Exact digit count and total written cost by distinct order

In the original reduction every occurrence contributed an entire
row. Each distinct matrix now contributes precisely one copy of each
position below its factorial width, independently of its prime tags.
-/

namespace HasseJump.CountingPosition.Paired
open HasseTreedepth Param Flat Finset
open AnchorOrder (Batch fours)

abbrev OrderData := ℕ × List (List Bool)

def matrices (ts : List Batch.Tagged) : Finset OrderData :=
  (ts.map fun t => t.2.val.val.1.code.toData).toFinset

def slots (d : OrderData) : Finset Key := {d} ×ˢ range (span (d.1 / 2))

def batch (ts : List Batch.Tagged) := bank (questions (ts.map expand))

private theorem slots_mem (k : Key) (d : OrderData) :
    k ∈ slots d ↔ k.1 = d ∧ k.2 < span (d.1 / 2) := by
  rw [slots,mem_product,mem_singleton,mem_range]

private theorem separate (s : Finset OrderData) : (s : Set OrderData).PairwiseDisjoint slots := by
  intro d _ e _ ne
  refine disjoint_left.mpr fun k x y => ?_
  exact ne (((slots_mem k d).mp x).1.symm.trans ((slots_mem k e).mp y).1)

theorem batch_keys (ts : List Batch.Tagged) :
    ((batch ts).map key).toFinset = (matrices ts).biUnion slots := by
  ext k
  rw [List.mem_toFinset,mem_biUnion]
  constructor
  · intro hit
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hit
    obtain ⟨m,small⟩ := bank_mem (qs := questions (ts.map expand)) hq
    obtain ⟨line,a,b⟩ := List.mem_flatten.mp m
    obtain ⟨z,c,rfl⟩ := List.mem_map.mp a
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp c
    change q ∈ (List.range (width t)).map (fun i => (t.2,i)) at b
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp b
    refine ⟨t.2.val.val.1.code.toData,?_,(slots_mem _ _).mpr ⟨rfl,small⟩⟩
    rw [matrices,List.mem_toFinset]
    exact List.mem_map.mpr ⟨t,ht,rfl⟩
  · rintro ⟨d,hd,m⟩
    rw [matrices,List.mem_toFinset] at hd
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hd
    obtain ⟨e,small⟩ := (slots_mem _ _).mp m
    have yes : relevant (t.2,k.2) = true := decide_eq_true small
    have hit : (t.2,k.2) ∈ questions (ts.map expand) := by
      refine List.mem_flatten.mpr ⟨(expand t).2,
        List.mem_map.mpr ⟨expand t,List.mem_map.mpr ⟨t,ht,rfl⟩,rfl⟩,?_⟩
      change (t.2,k.2) ∈ (List.range (width t)).map (fun i => (t.2,i))
      exact List.mem_map.mpr ⟨k.2,List.mem_range.mpr (relevant_limit _ yes),rfl⟩
    have eq : key (t.2,k.2) = k := Prod.ext e.symm rfl
    rw [← eq]
    exact bank_hit hit yes

theorem batch_sum (ts : List Batch.Tagged) (rate : OrderData → ℕ) :
    ((batch ts).map fun q => rate (key q).1).sum =
      ∑ d ∈ matrices ts, span (d.1 / 2) * rate d := by
  have nd : ((batch ts).map key).Nodup := bank_nodup (questions (ts.map expand))
  have regroup := List.sum_toFinset (fun k : Key => rate k.1) nd
  rw [List.map_map,batch_keys,sum_biUnion (separate _)] at regroup
  refine regroup.symm.trans (sum_congr rfl fun d _ => ?_)
  have constAt : ∀ k ∈ slots d, rate k.1 = rate d := fun k h =>
    congrArg rate ((slots_mem _ _).mp h).1
  rw [sum_congr rfl constAt,sum_const,nsmul_eq_mul,slots,card_product,card_singleton,
    card_range,one_mul,Nat.cast_id]

theorem batch_length (ts : List Batch.Tagged) :
    (batch ts).length = ∑ d ∈ matrices ts, span (d.1 / 2) := by
  simpa only [sum_map_const',mul_one] using batch_sum ts (fun _ => 1)

private theorem written (qs : List Question)
    (small : ∀ q ∈ qs, relevant q = true) :
    csize qs ≤ (qs.map fun q => 16 * ((key q).1.1 + 1)^2).sum + 1 := by
  induction qs with
  | nil => exact le_refl _
  | cons q qs ih =>
    have tail := ih fun p hp => small p (List.mem_cons_of_mem _ hp)
    have le : q.2 < fours.size q.1 * fours.size q.1 + 1 :=
      relevant_limit q (small q List.mem_cons_self)
    have cost : csize q + 1 ≤ 16 * ((key q).1.1 + 1)^2 := by
      change csize q.1 + (q.2 + 1) + 1 + 1 ≤ 16 * (fours.size q.1 + 1)^2
      nlinarith [four_code q.1]
    rw [csize_cons,List.map_cons,List.sum_cons]
    omega

theorem batch_size (ts : List Batch.Tagged) :
    csize (batch ts) ≤
      (∑ d ∈ matrices ts, span (d.1 / 2) * (16 * (d.1 + 1)^2)) + 1 := by
  rw [← batch_sum ts (fun d => 16 * (d.1 + 1)^2)]
  exact written (batch ts) fun _ m =>
    decide_eq_true (bank_mem (qs := questions (ts.map expand)) m).2

end HasseJump.CountingPosition.Paired
