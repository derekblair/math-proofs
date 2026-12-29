import MathProofs.HasseJump.ExpressionProbeTableSeed

/-! # First arrivals and preservation of earlier witnesses -/

namespace HasseJump.Clique.Search.Probe.Table
open HasseTreedepth Param Finset
open Profiles (target)

variable {p : Poset} {f : Check} {W U : Finset (Fin p.code.N)}
  {b : Bank} {B : Finset (Fin p.code.N × Bool)} {s : Tickets} {j : ℕ}

theorem first_mem {α : Type} {xs : List α} (h : xs.length ≠ 0) (d : α) :
    xs.getD 0 d ∈ xs := by
  cases xs with
  | nil => exact (h rfl).elim
  | cons x l => exact List.mem_cons_self

theorem has_item {α : Type} {xs : List α} {a : α} (h : a ∈ xs) : xs.length ≠ 0 := by
  cases xs with
  | nil => exact (List.not_mem_nil h).elim
  | cons x l => exact Nat.succ_ne_zero _

def old (s : Tickets) (x : ℕ) := (s.filter fun a => decide (a.1.1 = x)).map Prod.snd

theorem old_iff (tab : LayerTable p W U B j s) (x : Fin p.code.N) :
    (old s x.val).length ≠ 0 ↔ x ∈ layer (target false p) W U B j := by
  constructor
  · intro h
    obtain ⟨a,ha,_⟩ := List.mem_map.mp (first_mem h [])
    obtain ⟨m,e⟩ := List.mem_filter.mp ha
    obtain ⟨t,ht,eq,_⟩ := tab.origin _ m
    have key : t.1 = x := Fin.ext ((congrArg Prod.fst eq).trans (of_decide_eq_true e))
    exact key ▸ (mem_product.mp ht).1
  · intro h
    obtain ⟨c,m⟩ := tab.has (x,false) (mem_product.mpr ⟨h,mem_univ _⟩)
    exact has_item (a := c) (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨m,decide_eq_true rfl⟩,rfl⟩)

theorem swap_iff (ok : Checks f) (h : Lists b B) (tab : LayerTable p W U B j s)
    (x : Fin p.code.N) :
    (swaps f p b s x.val).length ≠ 0 ↔ Arc (target false p) (layer (target false p) W U B j) B x := by
  constructor
  · intro ne
    obtain ⟨⟨a,u⟩,ha,_⟩ := List.mem_map.mp (first_mem ne [])
    obtain ⟨mem,test⟩ := List.mem_filter.mp ha
    obtain ⟨ma,mu⟩ := List.mem_product.mp mem
    obtain ⟨t,ht,eq,_⟩ := tab.origin _ ma
    obtain ⟨q,hq,rfl⟩ := h.origin _ mu
    change (decide (q.1.val = x.val) && !f (p,drop b (name q),a.1)) = true at test
    rw [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
      ← eq,ok p (h.remove q) t] at test
    exact ⟨t,ht,q,hq,Fin.ext test.1,test.2⟩
  · rintro ⟨t,ht,q,hq,eq,lost⟩
    obtain ⟨c,m⟩ := tab.has t ht
    refine has_item (a := name t :: drop c (name q)) (List.mem_map.mpr
      ⟨((name t,c),name q),List.mem_filter.mpr ⟨List.mem_product.mpr ⟨m,h.has q hq⟩,?_⟩,rfl⟩)
    change (decide (q.1.val = x.val) && !f (p,drop b (name q),name t)) = true
    rw [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
      ok p (h.remove q) t]
    exact ⟨congrArg Fin.val eq,lost⟩

theorem options_iff (ok : Checks f) (h : Lists b B) (tab : LayerTable p W U B j s)
    {x : Fin p.code.N} (freeOwner : x ∈ U \ W) :
    (options f p b s x.val).length ≠ 0 ↔ x ∈ layer (target false p) W U B (j+1) := by
  change (old s x.val ++ swaps f p b s x.val).length ≠ 0 ↔ _
  rw [List.length_append,step_iff,and_iff_right freeOwner,← old_iff tab x]
  have e := swap_iff ok h tab x
  unfold Arc at e
  rw [← e]
  omega

end HasseJump.Clique.Search.Probe.Table
