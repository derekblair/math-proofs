import HasseGapRemainder

/-! Submit any distinct maximal gaps, in any order. The submitted
slices need only cover the same set. They may even overlap. A slice
endpoint inside a gap never causes an extra unit of credit. -/
namespace HasseCounting.Stack.Replay.Batch.Issued

def volume (ys : Ranges) := (ys.map fun r => r.2-r.1).sum
def selectedGap (ys : Ranges) (r : ℕ × ℕ) := decide (r ∈ ys)

variable {stop prior : ℕ} {xs ys zs : Ranges}

private theorem added_set (order : Spaced 0 stop xs) (nd : ys.Nodup)
    (holes : ∀ r ∈ ys, r ∈ xs) :
    ∃ s : Finset ℕ, s.card = volume ys ∧ ∀ i, i ∈ s ↔ Contains ys i := by
  induction ys with
  | nil => exact ⟨∅,rfl,by simp [Contains]⟩
  | cons r ys ih =>
    obtain ⟨a,b⟩ := r
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nd
    have tail : ∀ r ∈ ys, r ∈ xs := fun r h => holes r (List.mem_cons_of_mem _ h)
    obtain ⟨s,size,mem⟩ := ih distinct tail
    have disjoint : Disjoint (Finset.Ico a b) s := by
      rw [Finset.disjoint_left]
      intro i hi hs
      obtain ⟨left,right⟩ := Finset.mem_Ico.mp hi
      obtain ⟨r,hr,low,high⟩ := (mem i).mp hs
      have same := order.unique (holes (a,b) List.mem_cons_self) (tail r hr) left right low high
      exact fresh (same.symm ▸ hr)
    refine ⟨Finset.Ico a b ∪ s,?_,?_⟩
    · rw [Finset.card_union_of_disjoint disjoint,Nat.card_Ico,size,volume,volume,
        List.map_cons,List.sum_cons]
    · intro i
      rw [Finset.mem_union,Finset.mem_Ico,mem,contains_cons]

theorem fill_count (old : count stop xs = some prior)
    (valid : ∀ r ∈ xs, r.1 ≤ r.2 ∧ r.2 ≤ stop)
    (nd : ys.Nodup) (holes : ∀ r ∈ ys, r ∈ gaps stop xs)
    (bounds : ∀ r ∈ zs, r.1 ≤ r.2 ∧ r.2 ≤ stop)
    (same : ∀ i, Contains ys i ↔ Contains zs i) :
    count stop (xs ++ zs) = some (prior + volume ys) := by
  obtain ⟨s,_,size,mem⟩ := count_exact old
  obtain ⟨t,more,hit⟩ := added_set (gaps_exact old).1 nd holes
  have disjoint : Disjoint s t := by
    rw [Finset.disjoint_left]
    intro i hs ht
    obtain ⟨r,hr,inside⟩ := (hit i).mp ht
    have miss : Contains (gaps stop xs) i := ⟨r,holes r hr,inside⟩
    exact (((gaps_exact old).2 i).mp miss).2 ((mem i).mp hs)
  obtain ⟨n,ok⟩ := count_bounded (limit := stop) (xs := xs ++ zs) (by
    intro r hr
    exact (List.mem_append.mp hr).elim (valid r) (bounds r))
  obtain ⟨u,_,card,all⟩ := count_exact ok
  have eq : u = s ∪ t := by
    ext i
    rw [all,contains_append,Finset.mem_union,mem,hit,same]
  rw [ok,← card,eq,Finset.card_union_of_disjoint disjoint,size,more]

theorem fill_gaps {n : ℕ} (old : count stop xs = some prior)
    (now : count stop (xs ++ zs) = some n) (holes : ∀ r ∈ ys, r ∈ gaps stop xs)
    (same : ∀ i, Contains ys i ↔ Contains zs i) :
    gaps stop (xs ++ zs) = (gaps stop xs).filter (fun r => !selectedGap ys r) := by
  apply gaps_deferred old now (selectedGap ys)
  intro i
  rw [← same]
  constructor
  · rintro ⟨r,mem,hit⟩
    exact ⟨r,of_decide_eq_true (List.mem_filter.mp mem).2,hit⟩
  · rintro ⟨r,mem,hit⟩
    exact ⟨r,List.mem_filter.mpr ⟨holes r mem,decide_eq_true mem⟩,hit⟩

end HasseCounting.Stack.Replay.Batch.Issued
