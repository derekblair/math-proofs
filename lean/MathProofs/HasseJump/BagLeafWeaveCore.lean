import MathProofs.HasseJump.BagLeafWeaveAttach

/-! # The common fork of the two input blocks and the local tree -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

variable {n k : ℕ} {L R B : Area n} {c : Config n} {v x y : Cell n}
  {g h t z l r a b u w j m : GuideTree n} {p q e f : Slot n}

/-- A dropped local successor can contain either private set. The
outgoing boundary sees exactly the local contribution. -/
theorem Joint.output (s : Joint c k L R x x.out.target t g h z) (d : World c k L R)
    (frame : Frame c L R x g h) (sub : v.bag ⊆ B) :
    Output ((L ∪ c.localBag) ∪ R) c.outgoing B k z
      ((keep v.bag c.outgoing x).map Slack.Head.target) := by
  unfold keep
  split
  · exact s.realizes
  rename_i off
  have a : x.seen ∩ c.outgoing ⊆ v.bag := by
    rw [active,decide_eq_true_eq] at off
    exact not_not.mp off
  exact ⟨small s.realizes,by rw [(s.zone d frame).restrict d.out]; exact a.trans sub⟩

theorem joinedGate (d : World c k L R) (ok : graphOK c v x y)
    (root : Frame c L R v g h) (left : Frame c L R x a u) (right : Frame c L R y b w)
    (one : Gate g.bag a b) (two : Gate h.bag u w)
    (i : Joint c k L R x x.out.target l a u j) (o : Joint c k L R y y.out.target r b w m) :
    Gate (combined v g h) j m := by
  have hl : v.bag ∩ x.seen ⊆ x.bag := (of_decide_eq_true ok.2.2.1).1
  have hr : v.bag ∩ y.seen ⊆ y.bag := (of_decide_eq_true ok.2.2.2.1).1
  have jl := i.zone d left
  have mr := o.zone d right
  refine ⟨?_,?_,jl.cross mr (ok.2.2.2.2.trans (subset_union_right.trans subset_union_left))
    (one.2.2.trans (subset_union_left.trans subset_union_left)) (two.2.2.trans subset_union_right)⟩
  · rw [i.root]
    exact (root.root d).cross jl (hl.trans (subset_union_right.trans subset_union_left))
      (one.1.trans (subset_union_left.trans subset_union_left)) (two.1.trans subset_union_right)
  rw [o.root]
  exact (root.root d).cross mr (hr.trans (subset_union_right.trans subset_union_left))
    (one.2.1.trans (subset_union_left.trans subset_union_left)) (two.2.1.trans subset_union_right)

theorem joinCore (d : World c k L R) (ok : graphOK c v x y) (ch : Charges c v)
    (base : Keeps t (.fork v.bag l r))
    (root : Frame c L R v g h) (left : Frame c L R x a u) (right : Frame c L R y b w)
    (one : Divide L c.first k p q g a b) (two : Divide R c.second k e f h u w)
    (i : Joint c k L R x x.out.target l a u j) (o : Joint c k L R y y.out.target r b w m) :
    Merged c k L R v (rawTarget c v x y) t g h := by
  have gate := joinedGate d ok root left right one.gate two.gate i o
  have sub : v.bag ⊆ combined v g h := subset_union_right.trans subset_union_left
  obtain ⟨z,s,real⟩ := mount_slots (root.choice d ch) (i.output d left sub)
    (o.output d right sub) i.linked o.linked gate
  refine ⟨z,s.bag,?_,s.linked,real,base.trans (s.covers sub i.localKeep o.localKeep),
    one.cover.trans (s.covers (subset_union_left.trans subset_union_left) i.first o.first),
    two.cover.trans (s.covers subset_union_right i.second o.second)⟩
  rw [s.names,i.names,o.names,one.names,two.names,ok.2.1,combined]
  ac_rfl

theorem raw_choice (frame : Frame c L R v g h) (d : World c k L R) (ch : Charges c v)
    (x y : Cell n) : combined v g h ∈ choices ((L ∪ c.localBag) ∪ R) c.outgoing k
      (rawTarget c v x y).mask (load (some (rawTarget c v x y))) := by
  unfold rawTarget
  generalize (keep v.bag c.outgoing x).map Slack.Head.target = s
  generalize (keep v.bag c.outgoing y).map Slack.Head.target = t'
  cases s <;> cases t' <;> exact frame.choice d ch

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
