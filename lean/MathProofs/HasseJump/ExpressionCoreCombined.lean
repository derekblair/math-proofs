import MathProofs.HasseJump.ExpressionCoreResidual
import MathProofs.HasseJump.ExpressionCoreDistance

/-! # A single total search retaining all three guarantees

Use only the leaf lists of the local and global candidates. The
primary guide guarantees success even off the promise. No input bit
indicates which of the exactness criteria holds.
-/

namespace HasseJump.Clique.Search.Cores
open HasseTreedepth Param Slots.Syntax
open Profiles (width)
open Exterior (Fast Tapes Orders)
open LocalSupports (PresentsAt adaptive)
open Probe.Table (build build_le build_spec)

def orderOf (s : Source) := Coded.leaves s.2.2

def guide (p : Poset) (s : Source) := Exterior.intervals p.code.N (orderOf s)

theorem guide_ok {d : Bool} {p : Poset} {s : Source} {j : ℕ}
    (h : PresentsAt d p s j) : Exterior.AdmitsOn d p (guide p s) j := by
  obtain ⟨t,pres,rfl⟩ := h
  exact Exterior.own_order pres

variable (d : Bool) (e : ℕ) (X : Poset → List ℕ) (p : Poset)

def both := guide p (search d e X p) ++ guide p (pieces d e X p)

def combined := build d (both d e X) p

theorem combined_time {M : CostModel} (gen : Fast M d (fun _ => True) X) :
    Fast M d (fun _ => True) (combined d e X) := by
  have f : PTS M orderOf := PTS.snd.snd'.comp Exterior.pts_leaves
  have global := ((search_time d e X gen).post f).intervals
  have parts := ((pieces_time d e X gen).post f).intervals
  have data : Fast M d (fun _ => True) (both d e X) :=
    (global.pair parts).post (z := fun z : Cuts.Numeric.Masks × Cuts.Numeric.Masks =>
      z.1 ++ z.2) (PTS.append' PTS.fst PTS.snd)
  exact Probe.Table.build_time data

theorem combined_spec :
    width d p ≤ (combined d e X p).1 ∧ (combined d e X p).1 ≤ (search d e X p).1 ∧
      PresentsAt d p (combined d e X p) (combined d e X p).1 := by
  obtain ⟨lo,_,_,t,pres,_,eq,_⟩ := build_spec d (both d e X) p
  obtain ⟨u,g,v⟩ := guide_ok (search_spec d e X p).2.2
  refine ⟨lo,build_le (D := both d e X) ?_,t,pres,eq⟩
  exact ⟨u,g.mono (fun _ a => List.mem_append_left _ a),v⟩

theorem dominates : (combined d e X p).1 ≤ (adaptive d e p).1 :=
  (combined_spec d e X p).2.1.trans (search_spec d e X p).2.1

def ExactCase :=
  (adaptive d e p).1 = width d p ∨ Around d e X p (width d p) ∨ LocalFit d e X p

theorem combined_exact (h : ExactCase d e X p) : (combined d e X p).1 = width d p := by
  apply Nat.le_antisymm _ (combined_spec d e X p).1
  rcases h with old | near | parts
  · exact (dominates d e X p).trans_eq old
  · exact (combined_spec d e X p).2.1.trans (search_le d e X p near)
  · obtain ⟨t,g,v⟩ := guide_ok (pieces_spec d e X p parts)
    apply build_le (D := both d e X)
    exact ⟨t,g.mono (fun _ a => List.mem_append_right _ a),v⟩

theorem family {M : CostModel} (gen : Fast M d (fun _ => True) X) :
    Tapes M d (ExactCase d e X) id ∧ Orders M d (ExactCase d e X) id := by
  have result : Tapes M d (ExactCase d e X) id := by
    refine ⟨combined d e X,restrict_fast (combined_time d e X gen) (fun _ _ => trivial),?_⟩
    exact fun q h => ⟨_,(combined_exact d e X q h).le,(combined_spec d e X q).2.2⟩
  exact ⟨result,result.orders⟩

theorem natural_family (M : CostModel) :
    Tapes M d (ExactCase d e natural) id ∧ Orders M d (ExactCase d e natural) id :=
  family d e natural (natural_time d M)

theorem combined_of_distance {k : ℕ} {S : Finset (Fin p.code.N)}
    (hk : 3 ≤ k) (many : k < S.card) (far : Far (Profiles.target false p) S k)
    (hit : Around d e X p (k+1)) : (combined d e X p).1 = width d p := by
  have le := (combined_spec d e X p).2.1.trans (search_le d e X p hit)
  exact Nat.le_antisymm (le.trans (lower d p hk many far)) (combined_spec d e X p).1

end HasseJump.Clique.Search.Cores
