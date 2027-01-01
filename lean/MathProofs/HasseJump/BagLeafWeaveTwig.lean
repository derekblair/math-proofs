import MathProofs.HasseJump.BagLeafWeaveAdvance
import MathProofs.HasseJump.BagLeafWeavePlay

/-! # Compatible child positions and deletion of unproductive successors -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide Slack

variable {n : ℕ} {B F L R : Area n} {c : Config n} {x y v : Cell n}
  {p q : Slot n} {t : Target n}

def Achieves (c : Config n) (B F : Area n) (p q : Slot n) (t : Target n) :=
  ∃ v, Plays c v ∧ v.bag = B ∧ v.seen = F ∧ v.fst = p ∧ v.snd = q ∧ Raises v.out.target t

/-- The old seen set F is remembered even if the branch disappears. -/
structure Twig (c : Config n) (B F : Area n) (x : Cell n) (p q o : Slot n) : Prop where
  present : x = blank ∨ (Plays c x ∧ ¬ x.seen ⊆ B)
  allowed : allows c.graph c.localBag B (x.bag,x.seen) = true
  small : x.seen ⊆ F
  retained : F ⊆ B ∪ x.seen
  first : x.fst = p
  second : x.snd = q
  liveL : p.isSome = active B c.first x
  liveR : q.isSome = active B c.second x
  output : BelowSlot ((keep B c.outgoing x).map Head.target) o

theorem active_blank (B S : Area n) : active B S blank = false := by
  simp [active,blank]

theorem keep_blank (B S : Area n) : keep B S blank = none := by
  simp [keep,active_blank]

theorem twig_blank (c : Config n) (off : F ⊆ B) : Twig c B F blank none none none :=
  ⟨.inl rfl,by simp [allows,blank],empty_subset _,off.trans subset_union_left,rfl,rfl,
    (active_blank _ _).symm,(active_blank _ _).symm,by rw [keep_blank]; exact .off⟩

theorem twig_keep (m : Plays c x) (use : ¬ x.seen ⊆ B)
    (al : allows c.graph c.localBag B (x.bag,x.seen) = true)
    (a : p.isSome = active B c.first x) (b : q.isSome = active B c.second x)
    (ep : x.fst = p) (eq : x.snd = q) (h : Raises x.out.target t) :
    Twig c B x.seen x p q (pruneAt c.outgoing B x.seen t) := by
  refine ⟨.inr ⟨m,use⟩,al,subset_rfl,subset_union_right,ep,eq,a,b,?_⟩
  unfold keep active pruneAt
  by_cases e : x.seen ∩ c.outgoing ⊆ B
  · simp only [e,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,ite_true]
    exact .off
  simp only [e,not_false_eq_true,decide_true,ite_true,ite_false]
  exact .on h

theorem Plays.ready (h : Plays c x) : Ready c.price c.cap x.out := by
  obtain ⟨S,a⟩ := h.support
  obtain ⟨_,_,b⟩ := (Discovery.mem_run (R := system c S.toList)).mp (a _ (by simp))
  exact output_ready b

theorem Twig.ready {o : Slot n} (h : Twig c B F x p q o) : Ready c.price c.cap x.out := by
  rcases h.present with rfl | ⟨m,_⟩
  · exact blank_ready c
  exact m.ready

theorem blank_flip (p q : Slot n) : follows p none q = follows p q none := by
  cases p with
  | none => cases q <;> rfl
  | some t => cases t <;> cases q <;> rfl

theorem left_blank (graph : graphOK c v blank y)
    (a : port v.bag c.first Cell.fst v blank y = true)
    (b : port v.bag c.second Cell.snd v blank y = true)
    (out : v.out = output c v blank y) :
    graphOK c v y blank ∧ port v.bag c.first Cell.fst v y blank = true ∧
    port v.bag c.second Cell.snd v y blank = true ∧ v.out = output c v y blank := by
  obtain ⟨sub,seen,l,r,_⟩ := graph
  rw [port,decide_eq_true_eq] at a b
  refine ⟨⟨sub,by rw [seen,union_comm blank.seen],r,l,by simp [blank]⟩,
    decide_eq_true ⟨a.2.1,a.1,a.2.2.1,(blank_flip _ _).symm.trans a.2.2.2⟩,
    decide_eq_true ⟨b.2.1,b.1,b.2.2.1,(blank_flip _ _).symm.trans b.2.2.2⟩,out.trans ?_⟩
  rw [output,output,keep_blank]
  cases keep v.bag c.outgoing y <;> rfl

theorem play_pair (l : x = blank ∨ (Plays c x ∧ ¬ x.seen ⊆ v.bag))
    (r : y = blank ∨ (Plays c y ∧ ¬ y.seen ⊆ v.bag))
    (g : graphOK c v x y) (fit : v.bag.card + load v.fst + load v.snd ≤ c.cap)
    (a : port v.bag c.first Cell.fst v x y = true)
    (b : port v.bag c.second Cell.snd v x y = true)
    (out : v.out = output c v x y) : Plays c v := by
  rcases l with rfl | ⟨ml,ul⟩ <;> rcases r with rfl | ⟨mr,ur⟩
  · exact .tip (decide_eq_true ⟨g,rfl,fit,a,b,out⟩)
  · obtain ⟨h,e,f,j⟩ := left_blank g a b out
    exact .one (decide_eq_true ⟨h,decide_eq_true ur,fit,e,f,j⟩) mr
  · exact .one (decide_eq_true ⟨g,decide_eq_true ul,fit,a,b,out⟩) ml
  exact .two (decide_eq_true ⟨g,decide_eq_true ⟨ul,ur⟩,fit,a,b,out⟩) ml mr

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
