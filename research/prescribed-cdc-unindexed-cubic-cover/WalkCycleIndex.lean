import CircuitIndex
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace PrescribedCoverAlgebra

open SimpleGraph
universe u
variable {V : Type u} {G : SimpleGraph V}

theorem walk_edge_index {a b : V} (p : G.Walk a b) (e : Sym2 V) :
    e∈p.edges ↔ ∃ j, j<p.length ∧ e=Sym2.mk (p.getVert j,p.getVert (j+1)) := by
  unfold Walk.edges
  rw [List.mem_iff_getElem]
  simp only [List.length_map,Walk.length_darts,List.getElem_map,Walk.darts_getElem_eq_getVert,Dart.edge]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨i,hi,h.symm⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨i,hi,h.symm⟩

def cycleVertex {a : V} (p : G.Walk a a) (i : Fin p.length) : V :=
  p.getVert (i.val+1)

theorem cycle_tail_size {a : V} (p : G.Walk a a) :
    p.support.tail.length=p.length := by simp [p.length_support]

theorem cycleVertex_eq_tail {a : V} (p : G.Walk a a) (i : Fin p.length) :
    cycleVertex p i = p.support.tail[i.val]'(by rw [cycle_tail_size]; exact i.isLt) := by
  unfold cycleVertex
  rw [p.getVert_eq_support_getElem (by have := i.isLt; omega),List.getElem_tail]

theorem cycleVertex_inj {a : V} {p : G.Walk a a} (h : p.IsCycle) :
    Function.Injective (cycleVertex p) := by
  intro i j he
  rw [cycleVertex_eq_tail,cycleVertex_eq_tail] at he
  apply Fin.ext
  exact h.support_nodup.getElem_inj_iff.mp he

theorem cycleVertex_range {a : V} {p : G.Walk a a} (h : p.IsCycle) (z : V) :
    (∃ i, cycleVertex p i=z) ↔ z ∈ p.support := by
  have same : z∈p.support.tail ↔ z∈p.support := by
    nth_rw 2 [p.support_eq_cons]
    simp only [List.mem_cons]
    constructor
    · exact Or.inr
    · rintro (rfl|ht)
      · exact p.end_mem_tail_support h.not_nil
      · exact ht
  rw [←same,List.mem_iff_getElem]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i.val,by rw [cycle_tail_size]; exact i.isLt,?_⟩
    simpa only [cycleVertex_eq_tail] using hi
  · rintro ⟨j,hj,he⟩
    have hh : j<p.length := by rwa [cycle_tail_size] at hj
    exact ⟨⟨j,hh⟩,(cycleVertex_eq_tail p ⟨j,hh⟩).trans he⟩

theorem cycleVertex_edges {a : V} {p : G.Walk a a} (hp : p.IsCycle) (e : Sym2 V) :
    e∈p.edges ↔ ∃ i : Fin p.length,
      e = Sym2.mk (cycleVertex p i,cycleVertex p
        (successor (by have := hp.three_le_length; omega) i)) := by
  let pos : 0<p.length := by have := hp.three_le_length; omega
  rw [walk_edge_index]
  constructor
  · rintro ⟨j,hj,h⟩
    by_cases hz : j=0
    · subst j
      let i : Fin p.length := ⟨p.length-1,by omega⟩
      refine ⟨i,?_⟩
      have he : p.length-1+1=p.length:=by omega
      simpa [cycleVertex,i,successor,he] using h
    · let i : Fin p.length := ⟨j-1,by omega⟩
      refine ⟨i,?_⟩
      have he : j-1+1=j := by omega
      have hn : j≠p.length := by omega
      simpa [cycleVertex,i,successor,he,hn] using h
  · rintro ⟨i,h⟩
    by_cases he : i.val+1=p.length
    · refine ⟨0,pos,?_⟩
      simpa [cycleVertex,successor,he] using h
    · refine ⟨i.val+1,by have := i.isLt; omega,?_⟩
      simpa [cycleVertex,successor,he] using h

#print axioms cycleVertex_inj
#print axioms cycleVertex_range
#print axioms cycleVertex_edges
end PrescribedCoverAlgebra
