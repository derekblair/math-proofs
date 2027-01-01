import MathProofs.HasseJump.ExpressionSaturate
import MathProofs.HasseJump.ExpressionSearch

/-! # A table indexed only by partial colourings

The link list depends only on the key. Append it before the exact
test. A rejected candidate need not even have the indicated colours.
-/

namespace HasseJump.Clique.Search.Saturated
open Term

variable {n k : ℕ}

def colourings (n k : ℕ) : List (PaintMap n k) :=
  functions none (none :: (List.finRange k).map some) (List.finRange n)

theorem covered (c : PaintMap n k) : c ∈ colourings n k :=
  (List.mem_product.mp (mem_keys (xs := List.finRange n) (ks := List.finRange k)
    (by simp) (by simp) (c,fun _ => false))).1

def charge (k : ℕ) := 1+k*k

def limit (n k : ℕ) := horizon n * charge k

variable (d : Bool) (G : Fin n → Fin n → Prop) [DecidableRel G]

def check (c : PaintMap n k) (t : Term (Fin n) (Fin k)) :=
  decide (t.nodes ≤ limit n k) &&
    (decide (∀ x, stamp t x = c x) && fitsBit d G (fun _ => false) t)

theorem check_iff (c : PaintMap n k) (t : Term (Fin n) (Fin k)) :
    check d G c t = true ↔ t.nodes ≤ limit n k ∧ stamp t = c ∧
      Fits d G (fun _ => false) t := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,fitsBit_iff]
  exact and_congr Iff.rfl (and_congr ⟨fun h => funext h,fun h => congrFun h⟩ Iff.rfl)

def select (ps : Bank (Fin n) (Fin k)) (c : PaintMap n k) :=
  best ((ps.map (links (pairs G c))).filter (check d G c))

def round (b : Bank (Fin n) (Fin k)) :=
  let ps := pool (List.finRange n) (List.finRange k) b
  (colourings n k).filterMap (select d G ps)

def table (k j : ℕ) : Bank (Fin n) (Fin k) := (round d G)^[j] []

theorem succ (k j : ℕ) : table d G k (j+1) = round d G (table d G k j) := by
  rw [table,Function.iterate_succ_apply',table]

theorem width_bound (k j : ℕ) : (table d G k j).length ≤ (colourings n k).length := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j => rw [succ]; exact List.length_filterMap_le ..

variable {d G} {j : ℕ} {t u : Term (Fin n) (Fin k)}

theorem entry (m : t ∈ table d G k j) :
    t.nodes ≤ limit n k ∧ Fits d G (fun _ => false) t := by
  cases j with
  | zero => exact (List.not_mem_nil m).elim
  | succ j =>
    rw [succ,round] at m
    obtain ⟨c,_,h⟩ := List.mem_filterMap.mp m
    unfold select at h
    have pass := (check_iff d G c t).mp (List.mem_filter.mp (best_some h).1).2
    exact ⟨pass.1,pass.2.2⟩

theorem store {f : Future (Fin k)} (irr : ∀ x, ¬ G x x)
    (sym : d = false → ∀ x y, G x y → G y x) (s : Same t u) (h : Fits d G f u)
    (size : t.nodes ≤ horizon n) (room : u.nodes + k*k ≤ t.nodes * charge k)
    (m : u ∈ pool (List.finRange n) (List.finRange k) (table d G k j)) :
    ∃ w ∈ table d G k (j+1), Same t w ∧ Fits d G f w ∧ w.nodes ≤ t.nodes * charge k := by
  let ps := pool (List.finRange n) (List.finRange k) (table d G k j)
  let c := stamp u
  let v := links (pairs G c) u
  obtain ⟨same,ok⟩ := complete h irr sym
  have len : v.nodes ≤ t.nodes * charge k := by
    change (links (pairs G c) u).nodes ≤ _
    rw [nodes_links]
    exact (Nat.add_le_add_left (pairs_bound c) _).trans room
  have test : check d G c v = true := (check_iff _ _ _ _).mpr
    ⟨len.trans (Nat.mul_le_mul_right _ size),stamp_eq.mpr same,ok⟩
  have hit : v ∈ (ps.map (links (pairs G c))).filter (check d G c) :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨u,m,rfl⟩,test⟩
  obtain ⟨w,e,le⟩ := best_le hit
  have pass := (check_iff d G c w).mp (List.mem_filter.mp (best_some e).1).2
  refine ⟨w,?_,stamp_eq.mp (pass.2.1.trans (stamp_eq.mpr s)),
    reuse h (stamp_eq.mp pass.2.1) pass.2.2,le.trans len⟩
  rw [succ,round]
  exact List.mem_filterMap.mpr ⟨c,covered c,e⟩

end HasseJump.Clique.Search.Saturated
