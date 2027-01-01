import MathProofs.HasseJump.BagLeafWeaveCore

/-! # Simultaneous alignment by two independent block inductions -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide Discovery

variable {n k : ℕ} {L R : Area n} {c : Config n} {v x y : Cell n}
  {g h t l r : GuideTree n} {p q e f : Slot n}
  {pool : List (Cell n)} {a : Kids (Cell n)}

structure Armed (c : Config n) (k : ℕ) (L R : Area n) (v : Cell n)
    (p q : Slot n) (t : GuideTree n) : Prop where
  projections : Projections c k v p q
  bag : v.bag ⊆ v.seen
  seen : v.seen ⊆ c.localBag
  charges : Charges c v
  run : ∀ {g h}, Feed L c.first k p g → Feed R c.second k q h →
    Merged c k L R v v.out.target t g h

theorem frame_of (d : World c k L R) (proj : Projections c k v p q)
    (bag : v.bag ⊆ v.seen) (seen : v.seen ⊆ c.localBag) (ch : Charges c v)
    (fg : Feed L c.first k p g) (fh : Feed R c.second k q h) : Frame c L R v g h :=
  ⟨bag.trans seen,seen,feed_side d.sym d.left proj.first ch.first fg,
    feed_side d.sym d.right proj.second ch.second fh⟩

theorem Armed.frame (m : Armed c k L R v p q t) (d : World c k L R)
    (fg : Feed L c.first k p g) (fh : Feed R c.second k q h) : Frame c L R v g h :=
  frame_of d m.projections m.bag m.seen m.charges fg fh

theorem fire (d : World c k L R) (rule : a ∈ (system c pool).rules v)
    (base : Keeps t (.fork v.bag l r))
    (il : Armed c k L R (left a) p q l) (ir : Armed c k L R (right a) e f r) :
    Armed c k L R v (consume v.fst p e) (consume v.snd q f) t := by
  obtain ⟨ok,_,_,one,two,_⟩ := fired_test rule
  have ch := rule_charges rule
  have proj := next_projections d.sym d.cap rule il.projections ir.projections
  have bs : v.bag ⊆ v.seen := by rw [ok.2.1]; exact subset_union_left
  have sub : v.seen ⊆ c.localBag := by
    rw [ok.2.1]
    exact union_subset ok.1 (union_subset il.seen ir.seen)
  let result := fun g h => Merged c k L R v (rawTarget c v (left a) (right a)) t g h
  have step (g h : GuideTree n) (u : Feed L c.first k (consume v.fst p e) g)
      (w : Feed R c.second k (consume v.snd q f) h) : result g h := by
    refine Feed.induct (P := fun z => result z h) u (port_follows one)
      il.projections.first.reads ir.projections.first.reads ?_ ?_
    · intro G a₁ a₂ fG first
      refine Feed.induct (P := result G) w (port_follows two)
        il.projections.second.reads ir.projections.second.reads ?_ ?_
      · intro H b₁ b₂ fH second
        obtain ⟨_,j⟩ := il.run first.left second.left
        obtain ⟨_,m⟩ := ir.run first.right second.right
        exact joinCore d ok ch base (frame_of d proj bs sub ch fG fH)
          (il.frame d first.left second.left) (ir.frame d first.right second.right)
          first second j m
      intro X Y D fh fx sm off prev
      obtain ⟨_,j⟩ := prev
      have full := frame_of d proj bs sub ch fG fh
      exact j.extendRight d bs (frame_of d proj bs sub ch fG fx) full fh.2.1
        (raw_choice full d ch _ _) sm off
    intro X Y D fg fx sm off prev
    obtain ⟨_,j⟩ := prev
    have full := frame_of d proj bs sub ch fg w
    exact j.extendLeft d bs (frame_of d proj bs sub ch fx w) full fg.2.1
      (raw_choice full d ch _ _) sm off
  refine ⟨proj,bs,sub,ch,?_⟩
  intro g h u w
  obtain ⟨_,m⟩ := step g h u w
  exact m.raise (output_spec rule il.projections.ready ir.projections.ready).2.1

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
