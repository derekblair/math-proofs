import MathProofs.DyadicRank.StoredRetainedBlock

/-! Relate the local source and target offsets to vertices before
permutation. The inverse is a parameter, so a table can replace idxOf. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
variable {n i a : ℕ} {o : Order (Fin n)} {vs : List (Fin n)} {f : Fin n → ℕ}

def Segment (f : Fin n → ℕ) (vs : List (Fin n)) (i a : ℕ) :=
  vs.map f = List.range' i a

theorem Segment.length (h : Segment f vs i a) : vs.length = a := by
  simpa only [List.length_map,List.length_range'] using congrArg List.length h

theorem Segment.bounds (h : Segment f vs i a) {x : Fin n} (hx : x ∈ vs.toFinset) :
    i ≤ f x ∧ f x < i+a := by
  have hm := List.mem_map_of_mem (f := f) (List.mem_toFinset.mp hx)
  rw [show vs.map f = _ from h,List.mem_range'_1] at hm
  exact hm

theorem Segment.split (h : Segment f vs i a) :
    Segment f (DyadicRank.left vs) i (a/2) ∧
    Segment f (DyadicRank.right vs) (i+a/2) (a-a/2) := by
  have hl := h.length
  unfold Segment at *
  rw [DyadicRank.left,DyadicRank.right,List.map_take,List.map_drop,h,hl,
    List.take_range'_of_length_ge (Nat.div_le_self ..),List.drop_range']
  simp

def Inverse (o : Order (Fin n)) (f : Fin n → ℕ) := ∀ x, f x = o.vertices.idxOf x

theorem Inverse.root (h : Inverse o f) : Segment f o.vertices 0 n := by
  apply List.ext_getElem
  · simp [Arena.length_eq]
  · intro j hj hk
    simp only [List.getElem_map,h _,o.nodup.idxOf_getElem,List.getElem_range',Nat.one_mul,
      Nat.zero_add]

theorem Inverse.lt (h : Inverse o f) (x : Fin n) : f x < n := by
  have hl := List.idxOf_lt_length_of_mem (Arena.covered o x)
  rw [Arena.length_eq] at hl
  rw [h x]; exact hl

theorem Inverse.mem (h : Inverse o f) (G : Route.Input n) (x y : Fin n) :
    f y ∈ Raw.positioned o G (f x) ↔ y ∈ G x := by
  have hx := h.lt x
  have he : vertex o ⟨f x,hx⟩ = x := by
    simp only [vertex,List.get_eq_getElem,h x,List.getElem_idxOf]
  rw [Raw.positioned,dite_eq_left hx,he,List.mem_map,h y]
  constructor
  · rintro ⟨z,hz,hy⟩
    exact (List.idxOf_inj (Arena.covered o z)).mp hy ▸ hz
  · exact fun hy => ⟨y,hy,rfl⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
