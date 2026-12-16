import MathProofs.PolyspacePoset.FramePrint

/-! The empty interval returns the unit. For a singleton,
disjointness supplies freshness and the signed invariant
bounds the two lists needed by the transition program. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume Division
namespace Weighted

def emptyStep : Action := fun s _ u v =>
  ∃ (p : Signed s) (b : Part s) (z : Strip), u = station p b ∅ ++ z ∧
    v = state (1 : Value s) z

theorem compile_empty : Compiles emptyStep := by
  intro X W s a u v m _ t h
  unfold emptyStep at h
  choose p b z g e using h
  obtain ⟨_,_,_,r⟩ := read_station m (t.eq g)
  exact mark_eq (print_state (a := fun i => (1 : Value (s i)))
    (one_marked m.precision) (preserve r)) (fun i => (e i).symm)

def singleStep : Action := fun s _ u v =>
  ∃ (p : Signed s) (b : Part s) (x : Vertex s) (z : Strip),
    admissible p b {x} ∧ u = station p b {x} ++ z ∧
    v = state (transition s.n p.form b x : Value s) z

theorem lone {s : Sample} {x : Vertex s} (h : ({x} : Part s) ⊆ core s) :
    names s {x} = [x] := by
  have a := names_len h
  have b := names_set h
  rw [Finset.card_singleton] at a
  obtain ⟨y,e⟩ := List.length_eq_one_iff.mp a
  rw [e] at b ⊢
  simpa using b

def singleLeaf {s : Sample} (p : Signed s) (b : Part s) (x : Vertex s)
    (h : admissible p b {x}) : Leaf where
  order := s
  term := p.term
  seen := names s b
  vertex := x
  fresh := by
    refine List.nodup_cons.mpr ⟨?_,names_unique _⟩
    rw [← List.mem_toFinset,names_set h.2.1]
    exact fun e => Finset.disjoint_left.mp h.2.2.2 e (Finset.mem_singleton_self _)
  factors := (Signed.limits h.1).1
  tests := (Signed.limits h.1).2

theorem compile_single : Compiles singleStep := by
  intro X W s a u v m _ t h
  unfold singleStep at h
  choose p b x z g e f using h
  obtain ⟨r,q,d,k⟩ := read_station m (t.eq e)
  have key : Makes W (fun i => (vertexKey (s i)).code (x i)) := by
    apply (Span.head q).eq
    intro i
    dsimp only [row]
    rw [lone (g i).2.2.1]; rfl
  let l := fun i => singleLeaf (p i) (b i) (x i) (g i)
  have w : LeafRows W l := ⟨m,d.core,r,key,d.sites,d.doors,edge_table d⟩
  have y : Marked W (fun i => bits ((l i).weight : Value (s i))) := by
    apply mark_eq w.weight
    intro i
    rw [bits,ZMod.val_natCast]
    exact (low_word ..).symm
  apply mark_eq (print_state (a := fun i => ((l i).weight : Value (s i))) y (preserve k))
  intro i
  rw [f i]
  change state (transition _ (p i).form (names (s i) (b i)).toFinset (x i) : Value (s i)) _ = _
  rw [names_set (g i).2.1]
  rfl

end Weighted

end PolyspacePoset.Store.Physical.Builder
