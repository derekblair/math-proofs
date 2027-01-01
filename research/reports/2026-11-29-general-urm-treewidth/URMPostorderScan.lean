import URMPostorderPacket

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Frontier

open URMTreewidth Finset

/-- Stream the number of occupied slots and its high water mark
from the leaf up. No vertex names or sets in the width computation. -/
def counts {V : Type} : NiceTD V → ℕ × ℕ
  | .leaf => (0,0)
  | .introV _ c => let z := counts c; (z.1+1,max (z.1+1) z.2)
  | .forgetV _ c => let z := counts c; (z.1-1,z.2)
  | .introE _ _ c => counts c
  | .join l r => let z := counts l; (z.1,max z.2 (counts r).2)

theorem counts_spec {V : Type} [DecidableEq V] {td : NiceTD V}
    {G : SimpleGraph V} {t : ℕ} (ok : td.SubtreeValid G t) :
    (counts td).1 = td.bag.card ∧ (counts td).2 ≤ t+1 ∧
    ∀ w, (counts td).2 ≤ w+1 → td.SubtreeValid G w := by
  induction td with
  | leaf => exact ⟨rfl,Nat.zero_le _,fun _ _ => trivial⟩
  | introV v c ih =>
    obtain ⟨eq,bound,changeWidth⟩ := ih ok.2.2
    have miss : v ∉ c.bag := fun hv => ok.1 (NiceTD.bag_subset_allVerts c hv)
    have cap := ok.2.1
    rw [card_insert_of_notMem miss] at cap
    simp only [counts,NiceTD.bag,eq,card_insert_of_notMem miss]
    refine ⟨trivial,max_le cap bound,fun w h => ⟨ok.1,?_,changeWidth w (max_le_iff.mp h).2⟩⟩
    rw [card_insert_of_notMem miss]
    exact (max_le_iff.mp h).1
  | forgetV v c ih =>
    obtain ⟨eq,bound,changeWidth⟩ := ih ok.2
    exact ⟨by rw [NiceTD.bag,card_erase_of_mem ok.1,counts,eq],bound,
      fun w h => ⟨ok.1,changeWidth w h⟩⟩
  | introE u v c ih =>
    obtain ⟨eq,bound,changeWidth⟩ := ih ok.2.2.2.2
    exact ⟨eq,bound,fun w h => ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,changeWidth w h⟩⟩
  | join l r hl hr =>
    obtain ⟨eq,bound,wl⟩ := hl ok.2.2.2.1
    obtain ⟨_,other,wr⟩ := hr ok.2.2.2.2
    refine ⟨eq,max_le bound other,fun w h => ?_⟩
    rw [counts] at h
    exact ⟨ok.1,ok.2.1,ok.2.2.1,wl w (max_le_iff.mp h).1,wr w (max_le_iff.mp h).2⟩

variable {p : ℕ}
abbrev Pairs (p : ℕ) := List (BitVec p × BitVec p)

/-- A scan compares both endpoints in every record, without early exit. -/
def seen (x : BitVec p) : Pairs p → Block Bool
  | [] => ⟨false,0⟩
  | (u,v)::xs =>
    let a := same x u
    let b := same x v
    let z := seen x xs
    ⟨a.bits || b.bits || z.bits,a.gates + b.gates + 2 + z.gates⟩

theorem seen_eq (x : BitVec p) (xs : Pairs p) :
    (seen x xs).bits = true ↔ x ∈ vertices xs := by
  induction xs with
  | nil => simp [seen,vertices]
  | cons e xs ih =>
    obtain ⟨u,v⟩ := e
    simp only [seen,vertices,mem_insert,Bool.or_eq_true,same_bits,ih,or_assoc]

theorem seen_cost (x : BitVec p) (xs : Pairs p) :
    (seen x xs).gates = xs.length * (32*p+4) := by
  induction xs with
  | nil => simp [seen]
  | cons e xs ih =>
    obtain ⟨u,v⟩ := e
    simp only [seen,List.length_cons,same,ih,Nat.succ_mul]
    omega

def scan (past : Pairs p) : Pairs p → Block (NiceTD (BitVec p))
  | [] => ⟨.leaf,0⟩
  | (u,v)::xs =>
    let a := seen u past
    let b := seen v past
    let c := seen u xs
    let d := seen v xs
    let z := scan ((u,v)::past) xs
    let child := if d.bits then z.bits else NiceTD.introV v z.bits
    let child := if c.bits then child else NiceTD.introV u child
    let node := NiceTD.introE u v child
    let node := if b.bits then node else NiceTD.forgetV v node
    ⟨if a.bits then node else NiceTD.forgetV u node,
      a.gates + b.gates + c.gates + d.gates + z.gates⟩

theorem scan_eq (past xs : Pairs p) :
    (scan past xs).bits = build (vertices past) xs := by
  induction xs generalizing past with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨u,v⟩ := e
    simp only [scan,build,leave,enter,seen_eq,ih,vertices]

theorem scan_cost (past xs : Pairs p) :
    (scan past xs).gates =
      xs.length * (2*(past.length + xs.length - 1)*(32*p+4)) := by
  induction xs generalizing past with
  | nil => simp [scan]
  | cons e xs ih =>
    obtain ⟨u,v⟩ := e
    simp only [scan,seen_cost,ih,List.length_cons]
    rw [show past.length+1+xs.length-1 = past.length+xs.length by omega,
        show past.length+(xs.length+1)-1 = past.length+xs.length by omega]
    ring

def prepare (g : Packet) : Source :=
  let td := (scan [] g.pairs).bits
  ⟨g.p,(counts td).2-1,g.w,td,g.rows⟩

theorem prepare_eq {g : Packet} {G : SimpleGraph (BitVec g.p)} {a : Input (BitVec g.p)}
    (h : g.Exact G a) : prepare g = g.source := by
  have ok := path_valid h.simple h.cover
  obtain ⟨_,upper,lower⟩ := counts_spec ok.1
  have small : (edgePath g.pairs).RootValid G ((counts (edgePath g.pairs)).2-1) :=
    ⟨lower _ (by omega),ok.2⟩
  have lo := path_minimal (path_linear g.pairs) small
  rw [edgePath,order_build] at lo
  have eq : (counts (edgePath g.pairs)).2 - 1 = pathWidth g.pairs :=
    le_antisymm (by omega) lo
  have tree : (scan [] g.pairs).bits = edgePath g.pairs := scan_eq _ _
  rw [prepare,tree,eq]
  rfl

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Frontier

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Frontier.counts_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Frontier.seen_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Frontier.seen_cost
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Frontier.scan_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Frontier.scan_cost
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Frontier.prepare_eq
