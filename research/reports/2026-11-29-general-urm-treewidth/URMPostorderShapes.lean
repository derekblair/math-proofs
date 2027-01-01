import URMPostorderShape

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape

open URMTreewidth
variable {p : ℕ}

/-- Allow either ordering of the endpoints at a leaf. Only the empty
input gets the empty shape. -/
def atoms : List (Sym2 (BitVec p)) → List (Shape (BitVec p))
  | [] => [.nil]
  | [e] =>
    let uv := endpointsOf e
    [.edge uv.1 uv.2,.edge uv.2 uv.1]
  | _ => []

theorem atoms_spec {es : List (Sym2 (BitVec p))} {q : Shape (BitVec p)}
    (h : q ∈ atoms es) : q.Trim ∧ q.edges = es := by
  cases es with
  | nil =>
    have eq : q = .nil := List.mem_singleton.mp h
    subst q
    exact ⟨trivial,rfl⟩
  | cons e es =>
    cases es with
    | nil =>
      simp only [atoms,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · exact ⟨trivial,congrArg (fun x => [x]) (endpointsOf_eq e)⟩
      · exact ⟨trivial,congrArg (fun x => [x]) (Sym2.eq_swap.trans (endpointsOf_eq e))⟩
    | cons => exact (List.not_mem_nil h).elim

theorem atoms_edge (u v : BitVec p) : edge u v ∈ atoms [s(u,v)] := by
  change edge u v ∈ [edge (orderedEnds u v).1 (orderedEnds u v).2,
    edge (orderedEnds u v).2 (orderedEnds u v).1]
  unfold orderedEnds
  split <;> simp

/-- Try every nonempty proper prefix as the left subtree. Fuel
bounds depth. Repeated edges are allowed by the enumeration. -/
def brackets : ℕ → List (Sym2 (BitVec p)) → List (Shape (BitVec p))
  | 0, _ => []
  | n+1, es =>
    atoms es ++ (List.range (es.length-1)).flatMap fun i =>
      (brackets n (es.take (i+1))).flatMap fun l =>
        (brackets n (es.drop (i+1))).map (fork l)

theorem nonempty_edges {q : Shape (BitVec p)} (h : q.Trim) (hne : q ≠ nil) :
    0 < q.edges.length := by
  induction q with
  | nil => contradiction
  | edge => exact Nat.zero_lt_succ _
  | fork l r ih _ =>
    have pos := ih h.2.2.1 h.1
    rw [fork_edges,List.length_append]
    omega

theorem brackets_spec {n : ℕ} {es : List (Sym2 (BitVec p))} {q : Shape (BitVec p)}
    (h : q ∈ brackets n es) : q.Trim ∧ q.edges = es := by
  induction n generalizing es q with
  | zero => exact (List.not_mem_nil h).elim
  | succ n ih =>
    rw [brackets,List.mem_append] at h
    rcases h with h|h
    · exact atoms_spec h
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
    obtain ⟨l,hl,h⟩ := List.mem_flatMap.mp h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    obtain ⟨tl,el⟩ := ih hl
    obtain ⟨tr,er⟩ := ih hr
    rw [List.mem_range] at hi
    refine ⟨⟨?_,?_,tl,tr⟩,by rw [fork_edges,el,er,List.take_append_drop]⟩
    · rintro rfl
      have z := congrArg List.length el
      rw [List.length_take] at z
      change 0 = _ at z
      omega
    · rintro rfl
      have z := congrArg List.length er
      rw [List.length_drop] at z
      change 0 = _ at z
      omega

theorem brackets_complete {q : Shape (BitVec p)} (h : q.Trim)
    {n : ℕ} (fuel : q.edges.length < n) : q ∈ brackets n q.edges := by
  induction q generalizing n with
  | nil =>
    cases n with
    | zero => omega
    | succ n =>
      rw [brackets,List.mem_append]
      exact Or.inl (List.mem_singleton_self _)
  | edge u v =>
    cases n with
    | zero => omega
    | succ n =>
      rw [brackets,List.mem_append]
      exact Or.inl (atoms_edge u v)
  | fork l r il ir =>
    cases n with
    | zero => omega
    | succ n =>
      have lp := nonempty_edges h.2.2.1 h.1
      have rp := nonempty_edges h.2.2.2 h.2.1
      rw [fork_edges,List.length_append] at fuel
      rw [fork_edges,brackets,List.mem_append]
      right
      refine List.mem_flatMap.mpr ⟨l.edges.length-1,?_,?_⟩
      · rw [List.mem_range,List.length_append]
        omega
      · rw [Nat.sub_add_cancel lp,List.take_left,List.drop_left]
        exact List.mem_flatMap.mpr ⟨l,il h.2.2.1 (by omega),
          List.mem_map.mpr ⟨r,ir h.2.2.2 (by omega),rfl⟩⟩

/-- An exhaustive search space, with no enumeration of vertex names.
The factorial permutation loop is outside the solver bound. -/
def candidates (es : List (Sym2 (BitVec p))) :=
  es.permutations.flatMap (brackets (es.length+1))

theorem candidates_iff {es : List (Sym2 (BitVec p))} {q : Shape (BitVec p)} :
    q ∈ candidates es ↔ q.Trim ∧ q.edges.Perm es := by
  constructor
  · intro h
    obtain ⟨xs,hx,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨t,e⟩ := brackets_spec hm
    exact ⟨t,e.symm ▸ List.mem_permutations.mp hx⟩
  · rintro ⟨t,e⟩
    exact List.mem_flatMap.mpr ⟨q.edges,List.mem_permutations.mpr e,
      brackets_complete t (by rw [e.length_eq]; omega)⟩

def best (es : List (Sym2 (BitVec p))) : Shape (BitVec p) :=
  ((candidates es).argmin width).getD nil

variable {G : SimpleGraph (BitVec p)} {es : List (Sym2 (BitVec p))}
  {td : NiceTD (BitVec p)} {t : ℕ}

theorem erase_mem (hn : es.Nodup) (he : (↑es.toFinset : Set _) = G.edgeSet)
    (ok : td.RootValid G t) : erase td ∈ candidates es := by
  refine candidates_iff.mpr ⟨erase_trim td,?_⟩
  apply (List.perm_ext_iff_of_nodup (erase_simple ok.1) hn).mpr
  intro e
  rw [← List.mem_toFinset,← List.mem_toFinset,erase_edges]
  change e ∈ (↑td.introEdges : Set _) ↔ e ∈ (↑es.toFinset : Set _)
  rw [ok.2.2,he]

theorem best_spec (hn : es.Nodup) (he : (↑es.toFinset : Set _) = G.edgeSet)
    (ok : td.RootValid G t) :
    (best es).Trim ∧ (best es).edges.Perm es ∧ (best es).width ≤ t := by
  have mem := erase_mem hn he ok
  unfold best
  cases h : (candidates es).argmin width with
  | none =>
    rw [List.argmin_eq_none.mp h] at mem
    contradiction
  | some q =>
    have hm : q ∈ (candidates es).argmin width := h
    obtain ⟨trim,eq⟩ := candidates_iff.mp (List.argmin_mem hm)
    exact ⟨trim,eq,(List.le_of_mem_argmin mem hm).trans (minimal ok)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.atoms_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.atoms_edge
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.nonempty_edges
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.brackets_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.brackets_complete
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.candidates_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.erase_mem
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.best_spec
