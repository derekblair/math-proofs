import MathProofs.DyadicRank.StoredCoverCells
import MathProofs.DyadicRank.StoredCoverBuckets

/-! Add every diagonal arc for grouping. The direct arc between
two representatives decides whether their endpoint classes are
inside the common set or disjoint from it. -/
namespace DyadicRank.StoredCover
open Finset
open Route (Input)
open MomentTwin (Maps)
open Sieve.Pinned (allowed mem_allowed sources)
variable {n : ℕ} {N : Input n} {C : Maps n} {i j x y : Fin n}

def loops (N : Input n) : Input n := fun x => x :: N x

theorem reflexive (N : Input n) (x : Fin n) : x ∈ loops N x := List.mem_cons_self

theorem row (h : C.Valid (loops N)) (hx : C.left x = i) (a : Fin n) :
    a ∈ loops N x ↔ a ∈ loops N i := by
  rw [← List.mem_toFinset,h.1 x,hx,List.mem_toFinset]

theorem column (h : C.Valid (loops N)) (hy : C.right y = j) (a : Fin n) :
    y ∈ loops N a ↔ j ∈ loops N a := by
  have hs (t : Fin n) : t ∈ loops N a ↔ a ∈ sources (loops N) t := by simp [sources]
  rw [hs,h.2 y,hy,← hs]

theorem inside (h : C.Valid (loops N)) (hd : j ∈ loops N i) :
    (∀ x, C.left x = i → x ∈ common (loops N) i j) ∧
    (∀ y, C.right y = j → y ∈ common (loops N) i j) :=
  ⟨fun x hx => (mem_common _ _ _ _).mpr
    ⟨(row h hx x).mp (reflexive N x),(row h hx j).mpr hd⟩,
   fun y hy => (mem_common _ _ _ _).mpr
    ⟨(column h hy i).mpr hd,(column h hy y).mp (reflexive N y)⟩⟩

theorem outside (h : C.Valid (loops N)) (hd : j ∉ loops N i)
    (hx : C.left x = i) (hy : C.right y = j) :
    x ≠ y ∧ allowed N x y = common (loops N) i j := by
  have hn : y ∉ loops N x := fun e => hd ((row h hx j).mp ((column h hy x).mp e))
  have hxy : x ≠ y := by rintro rfl; exact hn (reflexive N x)
  refine ⟨hxy,?_⟩
  ext a
  rw [mem_allowed,mem_common,← row h hx,← column h hy]
  constructor
  · exact fun u => ⟨List.mem_cons_of_mem _ u.2.2.1,List.mem_cons_of_mem _ u.2.2.2⟩
  · rintro ⟨ha,hb⟩
    have hu : a ≠ x := fun e => hn (e ▸ hb)
    have hv : a ≠ y := fun e => hn (e ▸ ha)
    exact ⟨hu,hv,(List.mem_cons.mp ha).resolve_left hu,
      (List.mem_cons.mp hb).resolve_left hv.symm⟩

end DyadicRank.StoredCover
