import MathProofs.HasseJump.BagLeafWeavePeel

/-! # Binarizing a joint position with zero, one or two retained successors -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

variable {n k i : ℕ} {U A B C : Area n} {s t : Target n} {p q : Slot n}
  {l r g z : GuideTree n}

def Gate (B : Area n) (l r : GuideTree n) :=
  B ∩ l.names ⊆ l.bag ∧ B ∩ r.names ⊆ r.bag ∧ l.names ∩ r.names ⊆ B

theorem Gate.swap (h : Gate B l r) : Gate B r l :=
  ⟨h.2.1,h.1,by rw [inter_comm]; exact h.2.2⟩

structure Socket (B : Area n) (l r z : GuideTree n) : Prop where
  bag : z.bag = B
  names : z.names = B ∪ (l.names ∪ r.names)
  linked : z.Linked
  left : Keeps l z
  right : Keeps r z

theorem Socket.swap (m : Socket B l r z) : Socket B r l z :=
  ⟨m.bag,by rw [m.names,union_comm l.names],m.linked,m.right,m.left⟩

theorem Socket.lift {w : GuideTree n} (m : Socket B l r z) (h : Lift z w) :
    Socket B l r w :=
  ⟨h.root.trans m.bag,h.names.trans m.names,h.linked,m.left.trans h.keeps,m.right.trans h.keeps⟩

theorem socket (ll : l.Linked) (lr : r.Linked) (gate : Gate B l r) :
    Socket B l r (.fork B l r) :=
  ⟨rfl,rfl,⟨ll,lr,gate⟩,
    fun _ m => ⟨_,mem_insert_of_mem (mem_union_left _ m),subset_rfl⟩,
    fun _ m => ⟨_,mem_insert_of_mem (mem_union_right _ m),subset_rfl⟩⟩

theorem socket_more (base : g.bag = B) (all : g.names = B ∪ l.names)
    (link : g.Linked) (keep : Keeps l g) (lr : r.Linked) (gate : Gate B l r) :
    Socket B l r (.fork g.bag g r) := by
  have ok : Gate g.bag g r := by
    rw [Gate,base,all,union_inter_distrib_right]
    exact ⟨inter_subset_left,gate.2.1,union_subset inter_subset_left gate.2.2⟩
  have h := socket link lr ok
  refine ⟨base,?_,h.linked,keep.trans h.left,h.right⟩
  rw [h.names,base,all,← union_assoc,← union_assoc,union_idempotent,union_assoc]

def Output (U A B : Area n) (k : ℕ) (g : GuideTree n) : Slot n → Prop
  | none => Small k g ∧ g.names ∩ A ⊆ B
  | some s => Realizes U A k s g

def Mounted (U A B : Area n) (k : ℕ) (s : Target n) (l r : GuideTree n) :=
  ∃ z, Socket B l r z ∧ Realizes U A k s z

theorem mount_one (c : B ∈ choices U A k C i) (a : Realizes U A k s l)
    (b : Output U A B k r none) (ll : l.Linked) (lr : r.Linked) (gate : Gate B l r) :
    Mounted U A B k (.fork C i s (.tip ∅ 0)) l r := by
  have temp := socket (B := B) ll (r := .tip ∅) trivial
    ⟨gate.1,inter_subset_right,by simp [GuideTree.names]⟩
  exact ⟨_,socket_more rfl (by rw [temp.names,GuideTree.names,union_empty])
    temp.linked temp.left lr gate,(pair c a pad).hide b.1 b.2⟩

theorem mount_none (c : B ∈ choices U A k C i) (a : Output U A B k l none)
    (b : Output U A B k r none) (ll : l.Linked) (lr : r.Linked) (gate : Gate B l r) :
    Mounted U A B k (.tip C i) l r := by
  have temp := socket (B := B) (l := .tip B) trivial ll
    ⟨inter_subset_left,gate.1,inter_subset_left⟩
  have seed : Realizes U A k (.tip C i) (.tip B) := ⟨_,.tip _ _,.tip c⟩
  exact ⟨_,socket_more rfl (by rw [temp.names,GuideTree.names,← union_assoc,union_idempotent])
    temp.linked temp.right lr gate,(seed.hide a.1 a.2).hide b.1 b.2⟩

theorem mount_slots (c : B ∈ choices U A k C i) (a : Output U A B k l p)
    (b : Output U A B k r q) (ll : l.Linked) (lr : r.Linked) (gate : Gate B l r) :
    Mounted U A B k (expandAt C i p q) l r := by
  cases p with
  | none =>
    cases q with
    | none => exact mount_none c a b ll lr gate
    | some t =>
      obtain ⟨_,h,f⟩ := mount_one (s := t) c b a lr ll gate.swap
      exact ⟨_,h.swap,f⟩
  | some s =>
    cases q with
    | none => exact mount_one (s := s) c a b ll lr gate
    | some t => exact ⟨_,socket ll lr gate,pair (s := s) (t := t) c a b⟩

/-- A terminal may hide the previous tree in its entirety. At a fork
prepend a bare copy and carry the old attachment at that copy. -/
theorem mount_copy (c : B ∈ choices U A k s.mask (load (some s)))
    (a : Realizes U A k s l) (b : Output U A B k r none)
    (ll : l.Linked) (lr : r.Linked) (gate : Gate B l r) : Mounted U A B k s l r := by
  cases s with
  | tip C i =>
    have off : l.names ∩ A ⊆ B := by
      rw [boundary a,Target.boundary,← (show B ∩ A = C from (mem_filter.mp c).2.1)]
      exact inter_subset_left
    exact mount_none c ⟨small a,off⟩ b ll lr gate
  | fork C i s t =>
    have temp := socket (B := B) ll (r := .tip ∅) trivial
      ⟨gate.1,inter_subset_right,by simp [GuideTree.names]⟩
    exact ⟨_,socket_more rfl (by rw [temp.names,GuideTree.names,union_empty])
      temp.linked temp.left lr gate,(again c a pad).hide b.1 b.2⟩

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
