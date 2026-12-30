import URMPostorderShuttlePins

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle

open URMTreewidth Pins Finset
variable {p t : ℕ}

/-- A traversal consumes a flat slot file. At a join, both subtrees
start with the original file. Every call records the cumulative number
of instructions executed inside slot sweeps. -/
def visit (t : ℕ) : NiceTD (BitVec p) → List Bool → Pins.Tape p t → ℕ → Option (Pins.Tape p t × ℕ)
  | .leaf,_,xs,n => some (.fixed (.inl 0) :: xs,n)
  | .introV v c,r,xs,n => do
    let (i,z) ← access .erase t r v
    visit t c z (.fixed (.inr (.inl i)) :: xs) (n + (code p (t+1)).length)
  | .forgetV v c,r,xs,n => do
    let (i,z) ← access .fill t r v
    visit t c z (.fixed (.inr (.inr (.inl i))) :: xs) (n + (code p (t+1)).length)
  | .introE u v c,r,xs,n => do
    let (i,z) ← access .look t r u
    let (j,w) ← access .look t z v
    visit t c w (.edge i j s(u,v) :: xs) (n + 2*(code p (t+1)).length)
  | .join l q,r,xs,n => do
    if height q ≤ height l then
      let (ys,m) ← visit t q r (.fixed (.inr (.inr (.inr (.inr false)))) :: xs) n
      visit t l r ys m
    else
      let (ys,m) ← visit t l r (.fixed (.inr (.inr (.inr (.inr true)))) :: xs) n
      visit t q r ys m

def calls {V : Type} : NiceTD V → ℕ
  | .leaf => 0
  | .introV _ c | .forgetV _ c => 1 + calls c
  | .introE _ _ c => 2 + calls c
  | .join l r => calls l + calls r

theorem calls_le {V : Type} (td : NiceTD V) : calls td ≤ 2 * td.nodeCount := by
  induction td <;> simp only [calls,NiceTD.nodeCount] <;> omega

def work (td : NiceTD (BitVec p)) (t : ℕ) := calls td * (code p (t+1)).length

theorem visit_eq {td : NiceTD (BitVec p)} {G : SimpleGraph (BitVec p)}
    {f : BitVec p → Fin (t+1)} {r : Pins.Slots p t}
    (h : td.SubtreeValid G t) (inv : Holds r td.bag f) (xs : Pins.Tape p t) (n : ℕ) :
    visit t td (file r) xs n = some (walk td r xs,n + work td t) := by
  unfold work
  induction td generalizing r f xs n with
  | leaf => simp [visit,walk,calls]
  | introV v c ih =>
    have fresh : v ∉ c.bag := fun m => h.1 (NiceTD.bag_subset_allVerts c m)
    simp only [visit,walk,calls,delete inv (mem_insert_self _ _),
      inv.index_eq (mem_insert_self _ _),Option.bind_eq_bind,Option.bind_some,
      ih h.2.2 (inv.clear fresh),add_mul,one_mul,Nat.add_assoc]
  | forgetV v c ih =>
    have size := NiceTD.bag_card_le h.2
    simp only [visit,walk,calls,insert_key inv h.1 size,Option.bind_eq_bind,Option.bind_some,
      ih h.2 (inv.place h.1 size),add_mul,one_mul,Nat.add_assoc]
  | introE u v c ih =>
    simp only [visit,walk,calls,lookup inv h.2.1,lookup inv h.2.2.1,
      inv.index_eq h.2.1,inv.index_eq h.2.2.1,Option.bind_eq_bind,Option.bind_some,
      ih h.2.2.2.2 inv,add_mul,Nat.add_assoc]
  | join l q hl hq =>
    have left : Holds r l.bag f := inv
    have right : Holds r q.bag f := h.1 ▸ left
    rw [visit,walk,calls]
    split <;> simp only [hl h.2.2.2.1 left,hq h.2.2.2.2 right,Option.bind_eq_bind,
      Option.bind_some,add_mul,Nat.add_assoc]
    rw [Nat.add_comm (calls q * _)]

theorem finish {td : NiceTD (BitVec p)} {G : SimpleGraph (BitVec p)}
    (h : td.RootValid G t) :
    visit t td (file (blank p t)) [] 0 = some (sockets t td,work td t) := by
  have inv : Holds (blank p t) td.bag (fun _ => 0) := by simp [Holds,h.2.1,blank]
  rw [visit_eq h.1 inv,walk_start h,Nat.zero_add]

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.calls_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.visit_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.finish
