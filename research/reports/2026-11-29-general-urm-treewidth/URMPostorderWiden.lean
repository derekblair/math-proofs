import URMPostorderStream
import URMPostorderCompact

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Stream

variable {b d w : ℕ}

/-- Transpose four constant words into one straight-line program.
The opcode tape depends only on the dimensions. -/
def columns : List Bool → List Bool → List Bool → List Bool → List Op
  | x::xs, y::ys, z::zs, u::us => .put x y z u :: columns xs ys zs us
  | _, _, _, _ => []

theorem columns_run (a b c d : List Bool) (h : b.length = a.length)
    (j : c.length = a.length) (k : d.length = a.length) (xs ys : List Bool) (r : Reg) :
    (columns a b c d).length = a.length ∧
    run (columns a b c d) (xs,ys,r) =
      some (xs,(if r.1 then choose r a b c d else
        List.replicate a.length false).reverse ++ ys,r) := by
  induction a generalizing b c d ys with
  | nil =>
    simp only [List.length_nil,List.length_eq_zero_iff] at h j k
    subst b c d
    simp [columns,run,choose]
  | cons a as ih =>
    cases b with
    | nil => simp at h
    | cons b bs =>
    cases c with
    | nil => simp at j
    | cons c cs =>
    cases d with
    | nil => simp at k
    | cons d ds =>
    simp only [List.length_cons,Nat.succ.injEq] at h j k
    specialize ih bs cs ds h j k ((r.1 && choose r a b c d)::ys)
    rw [columns,List.length_cons,List.length_cons,ih.1,run,step,Option.bind_some,ih.2]
    rcases r with ⟨_|_,_|_,_|_⟩ <;> simp [choose,List.replicate_succ]

def literal (b d w : ℕ) (x y : Bool) :=
  (payloadCodec b d w).write (expandWord (b := b) d w (0,x,y)).2

def field (b d w : ℕ) :=
  let z := literal b d w
  columns (z false false) (z false true) (z true false) (z true true)

theorem field_run (b d w : ℕ) (xs ys : List Bool) (r : Reg) :
    (field b d w).length = payloadBits b d w ∧
    run (field b d w) (xs,ys,r) = some (xs,(if r.1 then literal b d w r.2.1 r.2.2
      else List.replicate (payloadBits b d w) false).reverse ++ ys,r) := by
  let z := literal b d w
  have len (x y : Bool) : (z x y).length = payloadBits b d w := Codec.fixed _ _
  have h := columns_run (z false false) (z false true) (z true false) (z true true)
    ((len _ _).trans (len _ _).symm) ((len _ _).trans (len _ _).symm)
    ((len _ _).trans (len _ _).symm) xs ys r
  rw [len] at h
  rcases r with ⟨_,_|_,_|_⟩ <;> exact h

def cell (b d w : ℕ) :=
  Op.tag :: (List.replicate (stateBits b) .copy ++ .take :: .sign :: field b d w)

theorem cell_io (tag x y : Bool) (addr : List Bool) (ha : addr.length = stateBits b) :
    Sends (cell b d w) (tag :: (addr ++ [x,y]))
      (tag :: (addr ++ (if tag then literal b d w x y else
        List.replicate (payloadBits b d w) false))) := by
  intro tail prev r
  have h := copies addr (x::y::tail) (tag::prev) (tag,r.2)
  rw [ha] at h
  refine ⟨(tag,x,y),?_⟩
  simp only [cell,List.cons_append,List.append_assoc,List.nil_append,run,step,
    Option.bind_some,run_append,h,(field_run b d w _ _ _).2,
    List.reverse_cons,List.reverse_append]

theorem cell_ok (b d w : ℕ) :
    Converts (tokenCodec b) (cellCodec b d w) (Option.map (expandWord d w)) (cell b d w) := by
  constructor
  · simp only [cell,List.length_cons,List.length_append,List.length_replicate,
      (field_run b d w [] [] (false,false,false)).1,rowBits,payloadBits]
    omega
  rintro (_|⟨addr,x,y⟩)
  · change Sends _ (false :: List.replicate (stateBits b + 2) false)
      (false :: List.replicate (stateBits b + payloadBits b d w) false)
    rw [List.replicate_add,List.replicate_add]
    exact cell_io false false false _ List.length_replicate
  · exact cell_io true x y _ ((Codec.word (stateBits b)).fixed addr)

def program (b d w : ℕ) :=
  let strip := times (cell b d w) (branches b)
  let table := times (times strip (2^stateBits b)) (2^stateBits b)
  List.replicate (stateBits b) Op.copy ++ times ([Op.copy,.copy] ++ table) (kinds b)

set_option maxHeartbeats 1200000 in
theorem program_ok (b d w : ℕ) :
    Converts (compactCodec b) (header b d w) (widen d w) (program b d w) :=
  (identity (Codec.word (stateBits b))).pair
    (((identity (Codec.flag.both Codec.flag)).pair
      ((((cell_ok b d w).vector (branches b)).index (addressOrder b)).index
        (addressOrder b))).index (kindOrder b))

theorem expand_file (b d w : ℕ) :
    Sends (program b d w) (compactFile b) ((header b d w).write (factory b d w).out) := by
  rw [← widen_factory]
  exact (program_ok b d w).2 _

/-- Simultaneous time and prefix storage bound with the entire code
charged. The first two tapes start at file and empty respectively. -/
theorem expansion_budget (b d w : ℕ) (r : Reg) :
    let z := (compactFile b,[],r)
    let y := resident b d w
    (program b d w).length ≤ 2*y ∧
    ∀ xs ys u, program b d w = xs ++ ys → run xs z = some u → live ys u ≤ 16*y+3 := by
  intro z y
  have head : stateBits b + kinds b * bankBits b d w ≤ y := Nat.le_add_right _ _
  have small : compactBits b ≤ y := compactBits_le b d w
  have len := (program_ok b d w).1
  refine ⟨by omega,?_⟩
  intro xs ys u eq h
  obtain ⟨s,full⟩ := expand_file b d w [] [] r
  simp only [List.append_nil,eq] at full
  have room := prefix_space full h
  simp only [List.length_reverse,Codec.fixed,compactFile_length,← eq] at room
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Stream

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Stream.columns_run
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Stream.field_run
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Stream.cell_io
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Stream.cell_ok
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Stream.program_ok
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Stream.expand_file
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Stream.expansion_budget
