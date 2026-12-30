import URMPostorderFoldFile

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold

variable {p : ℕ}

/-- Simultaneous files at one comparison. This counts the old
incumbent, the incoming choice and the entire replacement. -/
def files (m : ℕ) (old : List Bool) (q : Shape (BitVec p)) :=
  old ++ pack q ++ offer m old q

/-- Instrument the same fold for the sum of the three file lengths.
The running sum is an observation, absent from the selector. -/
def audit (m : ℕ) (a : List Bool × ℕ) (q : Shape (BitVec p)) : List Bool × ℕ :=
  let next := pack q
  let out := compareFiles p m a.1 next
  (out,a.2 + (a.1.length + next.length + out.length))

variable {g : Packet} {xs : List (Shape (BitVec g.p))} {q : Shape (BitVec g.p)}

theorem pack_bound (h : q ∈ candidates g.edges) : (pack q).length ≤ g.bits.length := by
  obtain ⟨trim,perm⟩ := candidates_iff.mp h
  have le := pack_le trim
  rw [perm.length_eq,Packet.edges,List.length_map,Packet.pairs,List.length_map] at le
  have pair := Nat.mul_le_mul_left g.rows.length
    (show 2*g.p+3 ≤ recordBits g.p g.w by unfold recordBits; omega)
  have sz := g.size
  omega

theorem prefix_bound (sub : xs ⊆ candidates g.edges) :
    (xs.foldl (offer g.edges.length) []).length ≤ g.bits.length := by
  rw [prefix_file sub]
  cases h : xs.argmin width with
  | none => exact Nat.zero_le _
  | some t => exact pack_bound (g := g) (sub (List.argmin_mem (show t ∈ xs.argmin width from h)))

theorem files_bound (sub : xs ⊆ candidates g.edges) (mem : q ∈ candidates g.edges) :
    (files g.edges.length (xs.foldl (offer g.edges.length) []) q).length ≤ 3*g.bits.length := by
  have post : xs ++ [q] ⊆ candidates g.edges := by
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact sub h
    · exact (List.mem_singleton.mp h).symm ▸ mem
  have a := prefix_bound (g := g) sub
  have b := pack_bound (g := g) mem
  have c := prefix_bound (g := g) post
  rw [List.foldl_append,List.foldl_cons,List.foldl_nil] at c
  rw [files,List.length_append,List.length_append]
  omega

theorem audit_bound (sub : xs ⊆ candidates g.edges) :
    let z := xs.foldl (audit g.edges.length) ([],0)
    z.1 = xs.foldl (offer g.edges.length) [] ∧ z.2 ≤ xs.length * (3*g.bits.length) := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | append_singleton xs q ih =>
    have pre : xs ⊆ candidates g.edges := fun _ h => sub (List.mem_append_left _ h)
    have mem : q ∈ candidates g.edges := sub (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨eq,le⟩ := ih pre
    have step := files_bound (g := g) pre mem
    rw [files,List.length_append,List.length_append] at step
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,audit,eq,List.length_append,
      List.length_cons,List.length_nil,Nat.succ_mul xs.length]
    exact ⟨rfl,Nat.add_le_add le step⟩

def traffic (g : Packet) := (scan g.edges (audit g.edges.length) ([],0)).2

theorem traffic_bound (g : Packet) :
    let m := g.rows.length
    traffic g ≤ Nat.factorial m * (2^m * catalan (m-1)) * (3*g.bits.length) := by
  intro m
  have sub : candidates g.edges ⊆ candidates g.edges := fun _ h => h
  have le := (audit_bound (g := g) sub).2
  have len : g.edges.length = m := by rw [Packet.edges,List.length_map,Packet.pairs,List.length_map]
  rw [candidates_length,len] at le
  rw [traffic,scan_eq,len]
  exact le

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.pack_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.prefix_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.files_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.audit_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.traffic_bound
