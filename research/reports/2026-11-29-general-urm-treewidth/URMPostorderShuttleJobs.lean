import URMPostorderShuttleTree
import URMPostorderStack

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle

open URMTreewidth Pins Finset
variable {p t d : ℕ}

theorem vector_write {α : Type} {n : ℕ} (c : Codec α n) (b : ℕ) (f : Fin b → α) :
    (Codec.vector b c).write f = (List.ofFn f).flatMap c.write := by
  induction b with
  | zero => simp [show (Codec.vector 0 c).write f = [] from rfl]
  | succ b ih =>
    have resize {α : Type} {m n : ℕ} (e : m = n) (z : Codec α n) :
        (Eq.mpr (congrArg (Codec α) e) z).write = z.write := by subst n; rfl
    let z := (c.both (Codec.vector b c)).via (fun f : Fin (b+1) → α =>
      (f 0,fun i => f i.succ)) Codec.prepend Codec.prepend_split
    have e : (b+1)*n = n+b*n := by rw [Nat.succ_mul,add_comm]
    rw [List.ofFn_succ,List.flatMap_cons,← ih]
    exact congrFun (resize e z) f

theorem word_write (x : BitVec p) : (Codec.word p).write x = word x := by
  have resize {α : Type} {m n : ℕ} (e : m = n) (z : Codec α m) :
      (z.resize e).write = z.write := by subst n; rfl
  change ((Codec.vector p Codec.flag).resize (mul_one p)).write _ = _
  rw [resize,vector_write]
  unfold word
  generalize List.ofFn _ = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,ih]; rfl

theorem file_write (a : Pins.Slots p t) : (codec p t).write a = file a := by
  rw [codec,vector_write,file]
  have eq : (Codec.flag.both (Codec.word p)).write = field := by
    funext y
    change [y.1] ++ (Codec.word p).write y.2 = _
    rw [word_write]
    rfl
  rw [eq]

def ready (G : SimpleGraph (BitVec p)) : Pending.Jobs p t → Prop
  | [] => True
  | (td,a)::js => td.SubtreeValid G t ∧
    (∃ f, Holds a td.bag f) ∧ ready G js

theorem ready_step {G : SimpleGraph (BitVec p)} {u : Pending.State p t}
    (h : ready G u.1) : ready G (Pending.step u).1 := by
  rcases u with ⟨_|⟨⟨td,a⟩,js⟩,xs⟩
  · exact h
  obtain ⟨ok,⟨f,inv⟩,tail⟩ := h
  cases td with
  | leaf => exact tail
  | introV v c =>
    have fresh : v ∉ c.bag := fun m => ok.1 (NiceTD.bag_subset_allVerts c m)
    exact ⟨ok.2.2,⟨_,inv.clear fresh⟩,tail⟩
  | forgetV v c => exact ⟨ok.2,⟨_,inv.place ok.1 (NiceTD.bag_card_le ok.2)⟩,tail⟩
  | introE u v c => exact ⟨ok.2.2.2.2,⟨_,inv⟩,tail⟩
  | join l q =>
    have left : Holds a l.bag f := inv
    have right : Holds a q.bag f := ok.1 ▸ left
    rw [Pending.step]
    split
    · exact ⟨ok.2.2.2.2,⟨_,right⟩,ok.2.2.2.1,⟨_,left⟩,tail⟩
    · exact ⟨ok.2.2.2.1,⟨_,left⟩,ok.2.2.2.2,⟨_,right⟩,tail⟩


/-- The table after the self-delimiting tree is consumed as raw bits.
The untouched suffix contains the pending siblings. -/
def node (td : NiceTD (BitVec p)) (r tail : List Bool) (xs : Pins.Tape p t) :
    Option (Pending.File p t) :=
  match td with
  | .leaf => some (tail,.fixed (.inl 0) :: xs)
  | .introV v c => do
    let (i,z) ← access .erase t r v
    some (treeBits c ++ z ++ tail,.fixed (.inr (.inl i)) :: xs)
  | .forgetV v c => do
    let (i,z) ← access .fill t r v
    some (treeBits c ++ z ++ tail,.fixed (.inr (.inr (.inl i))) :: xs)
  | .introE u v c => do
    let (i,z) ← access .look t r u
    let (j,w) ← access .look t z v
    some (treeBits c ++ w ++ tail,.edge i j s(u,v) :: xs)
  | .join l q =>
    if height q ≤ height l then
      some (treeBits q ++ r ++ treeBits l ++ r ++ tail,
        .fixed (.inr (.inr (.inr (.inr false)))) :: xs)
    else some (treeBits l ++ r ++ treeBits q ++ r ++ tail,
        .fixed (.inr (.inr (.inr (.inr true)))) :: xs)

def tick (d : ℕ) (u : Pending.File p t) : Option (Pending.File p t) := do
  if u.1.isEmpty then return u
  let (td,bits) ← readTree p d u.1
  let n := (t+1)*(1+p)
  node td (bits.take n) (bits.drop n) u.2

theorem tick_file {G : SimpleGraph (BitVec p)} {u : Pending.State p t}
    (h : ready G u.1) (le : Pending.remaining u.1 ≤ d) :
    tick d (Pending.file u) = some (Pending.file (Pending.step u)) := by
  rcases u with ⟨_|⟨⟨td,a⟩,js⟩,xs⟩
  · rfl
  have small : td.nodeCount ≤ d := (Nat.le_add_right _ (Pending.remaining js)).trans le
  have ne : ∀ rest, (treeBits td ++ rest).isEmpty = false := by intro rest; cases td <;> rfl
  have len := file_length a
  simp only [tick,Pending.file,Pending.push,List.append_assoc,ne,Bool.false_eq_true,ite_false,
    readTree_bits td small,Option.bind_eq_bind,Option.bind_some,file_write,
    List.take_left' len,List.drop_left' len]
  obtain ⟨ok,⟨f,inv⟩,_⟩ := h
  cases td with
  | leaf => rfl
  | introV v c =>
    simp only [node,delete inv (mem_insert_self _ _),Option.bind_eq_bind,Option.bind_some,
      Pending.step,Pending.push,inv.index_eq (mem_insert_self _ _),file_write,List.append_assoc]
  | forgetV v c =>
    simp only [node,insert_key inv ok.1 (NiceTD.bag_card_le ok.2),Option.bind_eq_bind,
      Option.bind_some,Pending.step,Pending.push,file_write,List.append_assoc]
  | introE u v c =>
    simp only [node,lookup inv ok.2.1,lookup inv ok.2.2.1,Option.bind_eq_bind,Option.bind_some,
      Pending.step,Pending.push,inv.index_eq ok.2.1,inv.index_eq ok.2.2.1,file_write,List.append_assoc]
  | join l q =>
    rw [node,Pending.step]
    split <;> simp only [Pending.push,file_write,List.append_assoc]


def pump (d : ℕ) : ℕ → Pending.File p t → Option (Pending.File p t)
  | 0,u => some u
  | n+1,u => (tick d u).bind (pump d n)

theorem pump_file {G : SimpleGraph (BitVec p)} {u : Pending.State p t}
    (n : ℕ) (h : ready G u.1) (le : Pending.remaining u.1 + u.2.length ≤ d) :
    pump d n (Pending.file u) = some (Pending.file (Pending.pump n u)) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [pump,tick_file (u := u) h ((Nat.le_add_right _ _).trans le),Option.bind_some,Pending.pump]
    exact ih (ready_step h) ((Pending.conserved u).le.trans le)

variable {td : NiceTD (BitVec p)} {G : SimpleGraph (BitVec p)}

theorem pump_start (h : td.RootValid G t) (n : ℕ) :
    pump td.nodeCount n (Pending.file (Pending.beginWith td t)) =
      some (Pending.file (Pending.pump n (Pending.beginWith td t))) := by
  apply pump_file (G := G)
  · exact ⟨h.1,⟨fun _ => 0,by simp [Holds,h.2.1,blank]⟩,trivial⟩
  · simp [Pending.beginWith,Pending.remaining]

theorem done (h : td.RootValid G t) :
    pump td.nodeCount td.nodeCount (Pending.file (Pending.beginWith td t)) =
      some ([],sockets t td) := by
  rw [pump_start h,Pending.finish h]
  rfl

/-- Retain the serialized boundary state while a sweep runs. The
allowance applies to every prefix of either sweep at an edge. -/
theorem combined_space (h : td.RootValid G t) (n : ℕ) :
    ∃ u : Pending.File p t,
      pump td.nodeCount n (Pending.file (Pending.beginWith td t)) = some u ∧
      ∀ (a spare : Pins.Slots p t) (m : Mode) (x : BitVec p) (xs ys : List Op) (s : State),
        code p (t+1) = xs ++ ys → run m xs (start (file a) x) = some s →
        (Pending.snapshot u spare).length + (cells s + 3*ys.length) ≤
          Pending.space p t td.nodeCount + workspace p (t+1) := by
  exact ⟨_,pump_start h n,fun a sp m x _ _ _ eq hr =>
    Nat.add_le_add (Pending.snapshot_le td n sp) (sweep_space m a x eq hr)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.vector_write
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.word_write
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.file_write
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.ready_step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.tick_file
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.pump_file
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.pump_start
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.done
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.combined_space
