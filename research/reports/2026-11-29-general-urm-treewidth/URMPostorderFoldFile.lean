import URMPostorderFold

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold

variable {p : ℕ}

/-- A fork needs one bit. A leaf uses two, followed in the
nonempty case by both ordered endpoint words. -/
def pack : Shape (BitVec p) → List Bool
  | .nil => [false,false]
  | .edge u v => false :: true :: ((Codec.word p).write u ++ (Codec.word p).write v)
  | .fork l r => true :: (pack l ++ pack r)

def read (p : ℕ) : ℕ → List Bool → Option (Shape (BitVec p) × List Bool)
  | 0,_ => none
  | _+1,false::false::xs => some (.nil,xs)
  | _+1,false::true::xs => do
    let (u,xs) ← (Codec.word p).read xs
    let (v,xs) ← (Codec.word p).read xs
    some (.edge u v,xs)
  | n+1,true::xs => do
    let (l,xs) ← read p n xs
    let (r,xs) ← read p n xs
    some (.fork l r,xs)
  | _+1,_ => none

theorem read_pack {q : Shape (BitVec p)} (h : q.Trim) {n : ℕ}
    (le : q.edges.length < n) (tail : List Bool) :
    read p n (pack q ++ tail) = some (q,tail) := by
  induction q generalizing n tail with
  | nil => cases n with
    | zero => omega
    | succ => rfl
  | edge u v =>
    cases n with
    | zero => omega
    | succ =>
      simp only [pack,List.cons_append,List.append_assoc,read,Codec.roundtrip,
        Option.bind_eq_bind,Option.bind_some]
  | fork l r il ir =>
    have lp := nonempty_edges h.2.2.1 h.1
    have rp := nonempty_edges h.2.2.2 h.2.1
    rw [fork_edges,List.length_append] at le
    cases n with
    | zero => omega
    | succ n =>
      have a : l.edges.length < n := by omega
      have b : r.edges.length < n := by omega
      simp only [pack,List.cons_append,List.append_assoc,read,il h.2.2.1 a,ir h.2.2.2 b,
        Option.bind_eq_bind,Option.bind_some]

theorem pack_exact {q : Shape (BitVec p)} (h : q.Trim) (ne : q ≠ nil) :
    (pack q).length + 1 = q.edges.length * (2*p+3) := by
  induction q with
  | nil => contradiction
  | edge u v =>
    simp only [pack,List.length_cons,List.length_append,Codec.fixed,edges,rows,
      List.length_map,List.length_nil]
    omega
  | fork l r il ir =>
    have a := il h.2.2.1 h.1
    have b := ir h.2.2.2 h.2.1
    rw [pack,List.length_cons,List.length_append,fork_edges,List.length_append,add_mul]
    omega

theorem pack_le {q : Shape (BitVec p)} (h : q.Trim) :
    (pack q).length ≤ q.edges.length * (2*p+3) + 2 := by
  by_cases e : q = nil
  · subst q; simp [pack]
  · have exactSize := pack_exact h e
    omega

/-- The empty file means no candidate has yet been visited. Even
the winner for a graph with no edges has a nonempty file. -/
def store : Option (Shape (BitVec p)) → List Bool
  | none => []
  | some q => pack q

def load (p m : ℕ) (xs : List Bool) := (read p (m+1) xs).map Prod.fst

theorem load_pack {es : List (Sym2 (BitVec p))} {q : Shape (BitVec p)}
    (h : q ∈ candidates es) : load p es.length (pack q) = some q := by
  obtain ⟨trim,perm⟩ := candidates_iff.mp h
  have le : q.edges.length < es.length+1 := by rw [perm.length_eq]; omega
  have eq := read_pack trim le []
  rw [List.append_nil] at eq
  rw [load,eq,Option.map_some]

theorem load_min {es : List (Sym2 (BitVec p))} {xs : List (Shape (BitVec p))}
    (sub : xs ⊆ candidates es) :
    load p es.length (store (xs.argmin width)) = xs.argmin width := by
  cases h : xs.argmin width with
  | none => rfl
  | some q => exact load_pack (sub (List.argmin_mem (show q ∈ xs.argmin width from h)))

/-- Both contenders pass through the reader. The decoder ignores
trailing bits. Only internally generated files are used. -/
def compareFiles (p m : ℕ) (old next : List Bool) : List Bool :=
  match load p m next with
  | none => old
  | some q => store (improve (load p m old) q)

def offer (m : ℕ) (old : List Bool) (q : Shape (BitVec p)) :=
  compareFiles p m old (pack q)

/-- Every intermediate incumbent is the first minimum of its prefix. -/
theorem prefix_file {es : List (Sym2 (BitVec p))} {xs : List (Shape (BitVec p))}
    (sub : xs ⊆ candidates es) :
    xs.foldl (offer es.length) [] = store (xs.argmin width) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs q ih =>
    have pre : xs ⊆ candidates es := fun _ h => sub (List.mem_append_left _ h)
    have mem : q ∈ candidates es := sub (List.mem_append_right _ (List.mem_singleton_self _))
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,ih pre,offer,compareFiles,
      load_pack mem,load_min pre]
    change _ = store ((xs ++ [q]).foldl improve none)
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]; rfl

def select (es : List (Sym2 (BitVec p))) : Shape (BitVec p) :=
  (load p es.length (scan es (offer es.length) [])).getD nil

theorem select_eq (es : List (Sym2 (BitVec p))) : select es = best es := by
  have sub : candidates es ⊆ candidates es := fun _ h => h
  rw [select,scan_eq,prefix_file sub,load_min sub,best]

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.read_pack
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.pack_exact
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.pack_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.load_pack
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.load_min
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.prefix_file
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.select_eq
