import MathProofs.HasseJump.ExpressionExteriorGuide
import MathProofs.HasseJump.ExpressionExteriorKey
import MathProofs.HasseJump.ExpressionCutMasks

/-! # A shortest witness for each listed support and exterior key -/

namespace HasseJump.Clique.Search.Exterior
open HasseTreedepth Param Slots.Syntax Term
open Cuts.Numeric (code Masks)
open Profiles (target)

def Listed (D : Masks) {n : ℕ} (S : Finset (Fin n)) := code S ∈ D

def slots (D : Masks) (k : ℕ) : List Slot := D ×ˢ Coded.rows k k

theorem slot_count (D : Masks) (k : ℕ) :
    (slots D k).length = D.length * capacity k k := by
  rw [slots,List.length_product,← List.length_map (f := Coded.decode k k) (as := Coded.rows k k),
    Coded.rows_eq,keys_length,List.length_finRange]

variable (d : Bool) (p : Poset) (D : Masks) {k : ℕ}

def select (ps : Bank (Fin p.code.N) (Fin k)) (a : Slot) :=
  best (ps.filter fun t => accepts d p a (named t))

def step (b : Bank (Fin p.code.N) (Fin k)) :=
  (slots D k).filterMap (select d p (pool (List.finRange p.code.N) (List.finRange k) b))

def table (k j : ℕ) : Bank (Fin p.code.N) (Fin k) := (step d p D)^[j] []

theorem succ (k j : ℕ) : table d p D k (j+1) = step d p D (table d p D k j) := by
  rw [table,Function.iterate_succ_apply',table]

theorem bound (k j : ℕ) :
    (table d p D k j).length ≤ D.length * capacity k k := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j => rw [succ,step,← slot_count]; exact List.length_filterMap_le ..

variable {d p D} {j : ℕ} {t u : Term (Fin p.code.N) (Fin k)}

private theorem allowed {n : ℕ} {b : Bank (Fin n) (Fin k)} {v : Term (Fin n) (Fin k)}
    (ih : ∀ w ∈ b, Guided (Listed D) w)
    (m : v ∈ pool (List.finRange n) (List.finRange k) b) (root : Listed D v.verts) :
    Guided (Listed D) v := by
  simp only [pool,List.mem_append] at m
  rcases m with (((a|a)|a)|a)|a
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp a
    exact root
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp a
    exact root
  · obtain ⟨q,mq,rfl⟩ := List.mem_map.mp a
    exact ih q.2 (List.mem_product.mp mq).2
  · obtain ⟨q,mq,rfl⟩ := List.mem_map.mp a
    exact ih q.2 (List.mem_product.mp mq).2
  · obtain ⟨q,mq,rfl⟩ := List.mem_map.mp a
    exact ⟨root,ih q.1 (List.mem_product.mp mq).1,ih q.2 (List.mem_product.mp mq).2⟩

theorem entry (m : t ∈ table d p D k j) :
    t.nodes ≤ horizon p.code.N ∧ Guided (Listed D) t := by
  induction j generalizing t with
  | zero => exact (List.not_mem_nil m).elim
  | succ j ih =>
    rw [succ,step] at m
    obtain ⟨a,ha,e⟩ := List.mem_filterMap.mp m
    unfold select at e
    obtain ⟨poolMem,test⟩ := List.mem_filter.mp (best_some e).1
    obtain ⟨len,same,_⟩ := (accepts_iff a).mp test
    refine ⟨len,allowed (fun w hw => (ih hw).2) poolMem ?_⟩
    rw [Listed,same]
    exact (List.mem_product.mp ha).1

theorem store {f : Future (Fin k)} (tw : t.Twins (target d p)) (root : Listed D t.verts)
    (s : Tracks (target d p) t u) (h : Fits d (target d p) f u)
    (size : t.nodes ≤ horizon p.code.N) (le : u.nodes ≤ t.nodes)
    (m : u ∈ pool (List.finRange p.code.N) (List.finRange k) (table d p D k j)) :
    ∃ w ∈ table d p D k (j+1), Tracks (target d p) t w ∧
      Fits d (target d p) f w ∧ w.nodes ≤ t.nodes := by
  obtain ⟨a,ha,hf,tag⟩ := address tw f
  let q : Slot := (code t.verts,a)
  let ps := pool (List.finRange p.code.N) (List.finRange k) (table d p D k j)
  have test : accepts d p q (named u) = true := by
    refine (accepts_iff q).mpr ⟨le.trans size,congrArg code s.support,(tag u s.support).mpr s,?_⟩
    simpa only [q,hf] using h
  have hit : u ∈ ps.filter (fun v => accepts d p q (named v)) := List.mem_filter.mpr ⟨m,test⟩
  obtain ⟨w,e,len⟩ := best_le hit
  obtain ⟨_,eq,digits,ok⟩ := (accepts_iff q).mp (List.mem_filter.mp (best_some e).1).2
  refine ⟨w,?_,(tag w (Cuts.Numeric.faithful eq)).mp digits,?_,len.trans le⟩
  · rw [succ,step]
    exact List.mem_filterMap.mpr ⟨q,List.mem_product.mpr ⟨root,ha⟩,e⟩
  · simpa only [q,hf] using ok

end HasseJump.Clique.Search.Exterior
