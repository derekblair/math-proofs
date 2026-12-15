import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! Direct graph input. Only an upper bound on face intersections and
double coverage of edges are needed. The three sectors at each vertex
and the full intersection rules will follow from cubicity. -/
namespace ProjectiveNine
open SimpleGraph Finset
variable {F V : Type} {G : SimpleGraph V}

/-- The facial walks of a polyhedral map. Each edge belongs to at least
two different walks. The walks are indexed without choosing an orientation
of the surface. -/
structure Facial (G : SimpleGraph V) (F : Type) [DecidableEq V] where
  base : F → V
  walk : ∀ f, G.Walk (base f) (base f)
  cycle : ∀ f, (walk f).IsCycle
  cover : ∀ {x y}, G.Adj x y →
    ∃ f g, f ≠ g ∧ s(x,y) ∈ (walk f).edges ∧ s(x,y) ∈ (walk g).edges
  cap : ∀ {f g}, f ≠ g → ((walk f).support.toFinset ∩ (walk g).support.toFinset).card ≤ 2

namespace Facial
variable [DecidableEq V] (C : Facial G F)

def rim (f : F) : Finset V := (C.walk f).support.toFinset

def outside [Fintype V] [Fintype F] : Finset V :=
  univ.filter fun x => ∀ f, x ∈ (C.walk f).support → (C.walk f).length ≠ 3

theorem size (f : F) : (C.rim f).card = (C.walk f).length := by
  have aux {x} (w : G.Walk x x) (p : w.IsCycle) : w.support.toFinset.card = w.length := by
    cases w with
    | nil => exact (p.ne_nil rfl).elim
    | cons e w =>
      have a := p.support_nodup
      rw [Walk.support_cons,List.tail_cons] at a
      rw [Walk.support_cons,List.toFinset_cons,insert_eq_of_mem (List.mem_toFinset.mpr w.end_mem_support),
        List.toFinset_card_of_nodup a,Walk.length_support,Walk.length_cons]
  exact aux _ (C.cycle f)

theorem turn {x f} (a : x ∈ C.rim f) :
    ∃ y z, y ≠ z ∧ G.Adj x y ∧ G.Adj x z ∧ y ∈ C.rim f ∧ z ∈ C.rim f := by
  have h := List.mem_toFinset.mp a
  let w := (C.walk f).rotate x h
  have p : w.IsCycle := (C.cycle f).rotate h
  refine ⟨w.snd,w.penultimate,p.snd_ne_penultimate,w.adj_snd p.not_nil,
    (w.adj_penultimate p.not_nil).symm,?_,?_⟩
  · exact List.mem_toFinset.mpr (((C.walk f).mem_support_rotate_iff x h).mp (w.getVert_mem_support 1))
  · exact List.mem_toFinset.mpr (((C.walk f).mem_support_rotate_iff x h).mp
      (w.getVert_mem_support (w.length-1)))

theorem on_edge {x y} (a : G.Adj x y) :
    ∃ f g, f ≠ g ∧ x ∈ C.rim f ∧ x ∈ C.rim g ∧ y ∈ C.rim f ∧ y ∈ C.rim g := by
  obtain ⟨f,g,d,h,k⟩ := C.cover a
  exact ⟨f,g,d,List.mem_toFinset.mpr ((C.walk f).fst_mem_support_of_mem_edges h),
    List.mem_toFinset.mpr ((C.walk g).fst_mem_support_of_mem_edges k),
    List.mem_toFinset.mpr ((C.walk f).snd_mem_support_of_mem_edges h),
    List.mem_toFinset.mpr ((C.walk g).snd_mem_support_of_mem_edges k)⟩

theorem connected {f} (B : Finset V) (n : ∃ x ∈ B, x ∈ C.rim f)
    (step : ∀ x ∈ B, ∀ y ∈ C.rim f, G.Adj x y → y ∈ B) :
    C.rim f ⊆ B := by
  have go {x y} (w : G.Walk x y) (h : x ∈ B) (s : ∀ z ∈ w.support, z ∈ C.rim f) :
      ∀ z ∈ w.support, z ∈ B := by
    induction w with
    | nil => simpa using h
    | @cons i j k e w ih =>
      simp only [Walk.support_cons,List.mem_cons] at s ⊢
      have sub (z) (a : z ∈ w.support) := s z (.inr a)
      have t := step i h j (sub _ w.start_mem_support) e
      rintro z (rfl|u)
      · exact h
      · exact ih t sub _ u
  obtain ⟨x,h,a⟩ := n
  have b := List.mem_toFinset.mp a
  intro y z
  refine go ((C.walk f).rotate x b) h (fun v r => ?_) y ?_
  · exact List.mem_toFinset.mpr (((C.walk f).mem_support_rotate_iff x b).mp r)
  · exact ((C.walk f).mem_support_rotate_iff x b).mpr (List.mem_toFinset.mp z)

end Facial
end ProjectiveNine
