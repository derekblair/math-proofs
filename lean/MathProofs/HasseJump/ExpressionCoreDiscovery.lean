import MathProofs.HasseJump.ExpressionCoreWindowTime

/-! # Searching near a computed permutation, with a bounded fallback

Use the earlier tape's leaf intervals as an additional list. The
result can only improve that tape. A fast permutation generator is
needed only on the family on which exactness is claimed.
-/

namespace HasseJump.Clique.Search.Cores
open HasseTreedepth Param Slots.Syntax
open Profiles (width target)
open Exterior (Fast Tapes AdmitsOn)
open LocalSupports (adaptive adaptive_spec PresentsAt)
open Probe.Table (build build_time build_spec build_le)

variable (d : Bool) (e : ℕ) (X : Poset → List ℕ) (p : Poset)

def Around (j : ℕ) :=
  ∃ t : Term (Fin p.code.N) (Fin j), t.Presents d (target d p) ∧
    Near (allowance d e p) (X p) (Coded.leaves (named t))

def extra := Exterior.intervals p.code.N (Coded.leaves (adaptive d e p).2.2) ++ patches d e X p

def search := build d (extra d e X)

theorem search_spec :
    width d p ≤ (search d e X p).1 ∧
    (search d e X p).1 ≤ (adaptive d e p).1 ∧
    PresentsAt d p (search d e X p) (search d e X p).1 := by
  obtain ⟨lo,_,_,v,ok,_,eq,_⟩ := build_spec d (extra d e X) p
  refine ⟨lo,build_le (D := extra d e X) ?_,v,ok,eq⟩
  obtain ⟨t,pres,s⟩ := (adaptive_spec d e p).2.2
  refine ⟨t,?_,pres⟩
  have leaf : Coded.leaves (adaptive d e p).2.2 = Coded.leaves (named t) :=
    congrArg (fun z : Source => Coded.leaves z.2.2) s
  rw [extra,leaf]
  have h : Exterior.Guided (Exterior.Listed
      (Exterior.intervals p.code.N (Coded.leaves (named t)))) t := by
    simpa using Exterior.leaf_intervals t [] []
  exact h.mono (fun _ a => List.mem_append_left _ a)

theorem search_le {j : ℕ} (h : Around d e X p j) : (search d e X p).1 ≤ j := by
  obtain ⟨t,pres,near⟩ := h
  obtain ⟨u,g,v⟩ := window_admits pres near
  apply build_le (D := extra d e X)
  exact ⟨u,g.mono (fun _ a => List.mem_append_right _ a),v⟩

theorem append_fast {M : CostModel} {u v : Poset → Cuts.Numeric.Masks}
    (a : Fast M d (fun _ => True) u) (b : Fast M d (fun _ => True) v) :
    Fast M d (fun _ => True) (fun p => u p ++ v p) :=
  (a.pair b).post (z := fun z : Cuts.Numeric.Masks × Cuts.Numeric.Masks => z.1 ++ z.2)
    (PTS.append' PTS.fst PTS.snd)

theorem search_time {M : CostModel} (gen : Fast M d (fun _ => True) X) :
    Fast M d (fun _ => True) (search d e X) := by
  have leaves : PTS M fun z : Source => Coded.leaves z.2.2 :=
    PTS.snd.snd'.comp Exterior.pts_leaves
  have old := ((LocalSupports.adaptive_time d e M).post leaves).intervals
  unfold search
  apply build_time
  unfold extra
  exact append_fast d old (patches_time d e gen)

theorem exact_near (h : Around d e X p (width d p)) : (search d e X p).1 = width d p :=
  le_antisymm (search_le d e X p h) (search_spec d e X p).1

theorem near_self (b : ℕ) (positive : 0 < b) (xs : List ℕ) : Near b xs xs := by
  rintro l r rfl
  have le : l.length ≤ (l ++ r).length := by simp
  refine ⟨l.length,le,0,Nat.zero_le _,?_,?_,?_⟩
  · exact positive
  · rw [List.take_left]
  · rw [Nat.add_zero,List.take_left]

/-- Only an order close to an optimum leaf order has to be produced.
A generator with a family promise incurs no cost assertion elsewhere. -/
def NearOrders (M : CostModel) (A : Poset → Prop) :=
  ∃ xs : Poset → List ℕ, Fast M d A xs ∧ ∀ q, A q →
    (xs q).Perm (List.range q.code.N) ∧ Around d e xs q (width d q)

theorem near_iff (M : CostModel) (A : Poset → Prop) :
    Tapes M d A id ↔ NearOrders d e M A := by
  constructor
  · rintro ⟨w,gen,ok⟩
    have leaves : PTS M fun z : Source => Coded.leaves z.2.2 :=
      PTS.snd.snd'.comp Exterior.pts_leaves
    refine ⟨_,gen.post leaves,fun q hq => ?_⟩
    obtain ⟨j,le,t,pres,eq⟩ := ok q hq
    have same : j = width d q :=
      le_antisymm le (((Profiles.original_spec d q).2.1 j).mp ⟨t,pres⟩)
    subst j
    unfold Around
    simp only [eq]
    exact ⟨Exterior.leaf_perm pres,t,pres,near_self (allowance d e q)
      (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.pow_pos (Nat.succ_pos _))) _⟩
  rintro ⟨xs,gen,ok⟩
  apply Exterior.Guides.tapes
  have size := restrict_fast (allowance_time d e M) (A := A) (fun _ _ => trivial)
  have f : PTS M fun q : Poset × ℕ × List ℕ => windows q.1.code.N q.2.1 q.2.2 :=
    pts_windows ((PTS.fst.comp pts_posetCode).comp pts_N) PTS.snd.fst' PTS.snd.snd'
  refine ⟨patches d e xs,((Exterior.fast_input M d A).pair (size.pair gen)).post f,?_⟩
  intro q hq
  obtain ⟨t,pres,h⟩ := (ok q hq).2
  exact window_admits pres h

end HasseJump.Clique.Search.Cores
