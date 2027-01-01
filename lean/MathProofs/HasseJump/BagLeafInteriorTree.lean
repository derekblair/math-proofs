import MathProofs.HasseJump.BagLeafInteriorRead

/-! # The local tree carried by a successful interior scan

The same labelled derivation that decodes both inputs gives a linked
tree for the local induced graph. Unary padding has no position cost.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior
open Finset Discovery Guide

variable {n d D : ℕ} {c : Config n} {pool : List (Cell n)}
  {v x y : Cell n} {t : Discovery.Tree (Cell n)} {g l r : GuideTree n}

def localTree : Discovery.Tree (Cell n) → GuideTree n
  | .tip u => .tip u.bag
  | .one u a => .fork u.bag (localTree a) (.tip ∅)
  | .two u a b => .fork u.bag (localTree a) (localTree b)

def positions : Discovery.Tree (Cell n) → ℕ
  | .tip _ => 1
  | .one _ a => positions a + 1
  | .two _ a b => positions a + positions b + 1

structure Local (c : Config n) (v : Cell n) (g : GuideTree n) : Prop where
  valid : Valid c.graph c.localBag g
  bag : g.bag = v.bag
  seen : g.names = v.seen
  cap : ∀ W ∈ g.bags, W.card ≤ c.cap

theorem local_tip (sub : v.bag ⊆ c.localBag) (eq : v.seen = v.bag) (fit : v.bag.card ≤ c.cap) :
    Local c v (.tip v.bag) := by
  refine ⟨⟨sub,trivial,?_⟩,rfl,eq.symm,?_⟩
  · intro z hz
    exact ((mem_sdiff.mp hz).2 (mem_sdiff.mp hz).1).elim
  intro W m
  rw [show W = v.bag from mem_singleton.mp m]
  exact fit

theorem local_blank (c : Config n) : Local c blank (.tip ∅) :=
  local_tip (empty_subset _) rfl (by simp [blank])

theorem local_join (sym : ∀ u w, c.graph u w = c.graph w u)
    (ok : graphOK c v x y) (fit : v.bag.card ≤ c.cap)
    (a : Local c x l) (b : Local c y r) : Local c v (.fork v.bag l r) := by
  obtain ⟨sub,eq,al,ar,apart⟩ := ok
  refine ⟨(valid_fork sym).mpr ⟨sub,a.valid,b.valid,?_,?_,?_⟩,rfl,?_,?_⟩
  · rwa [row,a.bag,a.seen]
  · rwa [row,b.bag,b.seen]
  · rwa [a.seen,b.seen]
  · rw [GuideTree.names,a.seen,b.seen,← eq]
  intro W m
  rcases mem_insert.mp m with h | h
  · exact h.symm ▸ fit
  exact (mem_union.mp h).elim (a.cap W) (b.cap W)

theorem local_ok (sym : ∀ u w, c.graph u w = c.graph w u)
    (b : Builds (system c pool) d v t) : Local c v (localTree t) := by
  induction b with
  | old _ ih => exact ih
  | tip _ rule =>
    obtain ⟨ok,_,fit,_⟩ := fired_test rule
    exact local_tip ok.1 (by simpa [left,right,blank] using ok.2.1) (by omega)
  | one _ rule _ ih =>
    obtain ⟨ok,_,fit,_⟩ := fired_test rule
    exact local_join sym ok (by omega) ih (local_blank c)
  | two _ rule _ _ il ir =>
    obtain ⟨ok,_,fit,_⟩ := fired_test rule
    exact local_join sym ok (by omega) il ir

theorem first_of_build (sym : ∀ u w, c.graph u w = c.graph w u)
    (b : Builds (system c pool) d v t) (le : d ≤ D) :
    ∃ j : Fin D, j.val < d ∧ First id j (localTree t) (positions t) := by
  induction b with
  | old _ ih =>
    obtain ⟨j,h,f⟩ := ih (Nat.le_of_succ_le le)
    exact ⟨j,Nat.lt_succ_of_lt h,f⟩
  | @tip d v _ _ => exact ⟨⟨d,le⟩,Nat.lt_succ_self _,.tip _ _⟩
  | @one d v x l _ rule child ih =>
    obtain ⟨j,h,f⟩ := ih (Nat.le_of_succ_le le)
    have fresh : ¬ x.seen ⊆ v.bag := of_decide_eq_true (fired_test rule).2.1
    refine ⟨⟨d,le⟩,Nat.lt_succ_self _,.one f h ?_⟩
    rwa [(local_ok sym child).seen]
  | @two d v x y l r _ rule bl br il ir =>
    obtain ⟨j,h,f⟩ := il (Nat.le_of_succ_le le)
    obtain ⟨i,e,g⟩ := ir (Nat.le_of_succ_le le)
    have fresh : ¬ x.seen ⊆ v.bag ∧ ¬ y.seen ⊆ v.bag :=
      of_decide_eq_true (fired_test rule).2.1
    refine ⟨⟨d,le⟩,Nat.lt_succ_self _,.two f g h e ?_ ?_⟩
    · rw [(local_ok sym bl).seen]
      exact fresh.1
    rw [(local_ok sym br).seen]
    exact fresh.2

theorem scan_bound {s u : Target n} (sym : ∀ i j, c.graph i j = c.graph j i)
    (m : v ∈ roots c pool s u) :
    let w := (scan c pool).read v
    let z := localTree w
    z.Linked ∧ z.names = c.localBag ∧ z.Covers c.graph ∧
      (∀ W ∈ z.bags, W.card ≤ c.cap) ∧ positions w ≤ pool.toFinset.card * max 1 c.localBag.card := by
  obtain ⟨key,eq,_⟩ := mem_filter.mp m
  have b : Builds (system c pool) pool.toFinset.card v ((scan c pool).read v) :=
    read_builds key
  have ok := local_ok sym b
  obtain ⟨_,_,f⟩ := first_of_build sym b le_rfl
  exact ⟨ok.valid.2.1,ok.seen.trans eq,ok.valid.covers sym,ok.cap,
    f.bound ok.valid.2.1 ok.valid.1⟩

end HasseJump.Frontier.Detour.Leaf.Port.Interior
