import MathProofs.ProjectiveNine.Frame

/-! A trace records exactly the internal vertices. The recursion forbids
repeating one of them. Closing a trace requires its base point to be
outside this set, and at least two other vertices. -/
namespace ProjectiveNine
open Finset

variable {V : Type} [DecidableEq V]

inductive Trace (G : V → V → Prop) : V → V → Finset V → Prop where
  | edge {x y} (xy : G x y) : Trace G x y ∅
  | step {x y z A} (xy : G x y) (tail : Trace G y z A) (new : y ∉ A) :
      Trace G x z (insert y A)

def Cycle (G : V → V → Prop) (A : Finset V) : Prop :=
  3 ≤ A.card ∧ ∃ x S, x ∉ S ∧ A = insert x S ∧ Trace G x x S

namespace Trace
variable {G H : V → V → Prop} {a b c : V} {A B : Finset V}

theorem join (h : Trace G a b A) (k : Trace G b c B)
    (p : b ∉ A) (q : b ∉ B) (d : Disjoint A B) : Trace G a c (insert b (A ∪ B)) := by
  induction h with
  | edge e => simpa using step e k q
  | @step x y z S e _ n ih =>
    rw [disjoint_insert_left] at d
    simp only [mem_insert,not_or] at p
    rw [insert_union,insert_comm]
    exact step e (ih k p.2 q d.2) (by simp [Ne.symm p.1,n,d.1])

theorem last (h : Trace G a b A) (e : G b c) (n : b ∉ A) : Trace G a c (insert b A) := by
  simpa using h.join (edge e) n (notMem_empty _) (disjoint_empty_right _)

theorem reverse (sym : ∀ {x y}, G x y → G y x) (h : Trace G a b A) : Trace G b a A := by
  induction h with
  | edge e => exact edge (sym e)
  | step e _ n ih => exact ih.last (sym e) n

theorem map (k : ∀ {x y}, G x y → H x y) (h : Trace G a b A) : Trace H a b A := by
  induction h with
  | edge e => exact edge (k e)
  | step e _ n ih => exact step (k e) ih n

end Trace

/-- A polygon as a connected two-regular subgraph on A. Its relation may
also be defined outside A. -/
structure RingOn (R : V → V → Prop) (A : Finset V) : Prop where
  sym : ∀ {x y}, R x y → R y x
  ne : ∀ {x y}, R x y → x ≠ y
  degree : ∀ {x y}, x ∈ A → y ∈ A → R x y →
    ∃ z ∈ A, z ≠ y ∧ R x z ∧ ∀ t ∈ A, R x t → t = y ∨ t = z
  reach : ∀ B : Finset V, B ⊆ A → B.Nonempty →
    (∀ x ∈ B, ∀ y ∈ A, R x y → y ∈ B) → B = A

namespace RingOn
variable {R : V → V → Prop} {A : Finset V}

/-- Follow the unused edge at the current endpoint. An internal vertex has
already used both its edges, so the first return is at the base point. -/
private theorem sweep (p : RingOn R A) {x y b c : V} {S : Finset V}
    (T : Trace R y c S) (H : R x y) (last : R b c)
    (bc : b ∈ insert y S)
    (path : insert x (insert y S) ⊆ A) (hc : c ∈ A)
    (cx : c ≠ x) (xs : x ∉ S) (ys : y ∉ S) (cs : c ∉ S) (cy : c ≠ y)
    (sat : ∀ v ∈ insert y S, ∀ u ∈ A, R v u →
      u ∈ insert x (insert y S) ∨ (u = c ∧ v = b)) :
    ∃ z S', z ∈ A ∧ z ≠ y ∧ R x z ∧ Trace R y z S' ∧
      x ∉ S' ∧ y ∉ S' ∧ z ∉ S' ∧ A = insert x (insert y (insert z S')) := by
  have hx := path (mem_insert_self _ _)
  have hy := path (mem_insert_of_mem (mem_insert_self _ _))
  have hb := path (mem_insert_of_mem bc)
  obtain ⟨w,hw,wb,cw,allc⟩ := p.degree hc hb (p.sym last)
  have wn : w ≠ c := (p.ne cw).symm
  have free : w ∉ insert y S := by
    intro h
    rcases sat w h c hc (p.sym cw) with t|t
    · simp [cx,cy,cs] at t
    · exact wb t.2
  by_cases wx : w = x
  · subst w
    refine ⟨c,S,hc,cy,p.sym cw,T,xs,ys,cs,Eq.symm (p.reach _ ?_ ⟨c,by simp⟩ ?_)⟩
    · intro v h
      simp only [mem_insert] at h
      rcases h with rfl|rfl|rfl|h
      · exact hx
      · exact hy
      · exact hc
      · exact path (by simp [h])
    · intro v hv u hu e
      simp only [mem_insert] at hv ⊢
      have rest : v ∈ insert y S → u = x ∨ u = y ∨ u = c ∨ u ∈ S := by
        intro h
        have z := sat v h u hu e
        simp only [mem_insert] at z
        tauto
      rcases hv with rfl|rfl|rfl|h
      · obtain ⟨z,_,_,_,allx⟩ := p.degree hx hy H
        have ez : c = z := (allx c hc (p.sym cw)).resolve_left cy
        rw [← ez] at allx
        exact (allx u hu e).elim (fun a => .inr (.inl a)) (fun a => .inr (.inr (.inl a)))
      · exact rest (mem_insert_self _ _)
      · have q := allc u hu e
        simp only [mem_insert] at bc
        grind
      · exact rest (mem_insert_of_mem h)
  have sub : insert x (insert y (insert c S)) ⊆ A := by
    rw [insert_comm y c,insert_comm x c]
    exact insert_subset hc path
  have ff := not_or.mp (mt mem_insert.mpr free)
  apply sweep p (T.last cw cs) H cw (mem_insert_of_mem (mem_insert_self _ _)) sub hw
    wx (by simp [Ne.symm cx,xs]) (by simp [Ne.symm cy,ys]) (by simp [wn,ff.2]) ff.1
  intro v hv u hu e
  rw [insert_comm y c] at hv
  rcases mem_insert.mp hv with rfl|h
  · rcases allc u hu e with rfl|rfl
    · simp only [mem_insert] at bc ⊢; tauto
    · exact .inr ⟨rfl,rfl⟩
  · have z := sat v h u hu e
    simp only [mem_insert] at z ⊢
    tauto
termination_by A.card - S.card
decreasing_by
  have : S ⊆ A := fun v hv => path (by simp [hv])
  have := card_lt_card (show S ⊂ A from ⟨this,fun k => cs (k hc)⟩)
  rw [card_insert_of_notMem cs]
  omega

theorem arc (p : RingOn R A) {x y z : V} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (e : R x y) (f : R x z) (d : y ≠ z) :
    ∃ S, Trace R y z S ∧ x ∉ S ∧ y ∉ S ∧ z ∉ S ∧ A = insert x (insert y (insert z S)) := by
  obtain ⟨c,hc,cx,g,all⟩ := p.degree hy hx (p.sym e)
  obtain ⟨w,S,hw,n,j,t,o⟩ := p.sweep (Trace.edge g) e g (mem_insert_self _ _)
    (insert_subset hx (insert_subset hy (empty_subset _))) hc cx
    (notMem_empty _) (notMem_empty _) (notMem_empty _) (p.ne g).symm (by
      intro v hv u hu a
      simp at hv
      subst v
      have := all u hu a
      simp only [mem_insert]
      tauto)
  obtain ⟨u,_,_,_,ax⟩ := p.degree hx hy e
  have q := (ax z hz f).resolve_left d.symm
  rw [← q] at ax
  obtain rfl := (ax w hw j).resolve_left n
  exact ⟨S,t,o⟩

theorem side (p : RingOn R A) {x y : V} (hx : x ∈ A) (hy : y ∈ A) (e : R x y) :
    ∃ S, Trace R x y S ∧ x ∉ S ∧ y ∉ S ∧ A = insert x (insert y S) := by
  obtain ⟨z,hz,n,g,_⟩ := p.degree hx hy e
  obtain ⟨S,t,l,m,r,zs⟩ := p.arc hx hz hy g e n
  exact ⟨insert z S, Trace.step g t m, by simp [p.ne g,l], by simp [n.symm,r],
    by rw [zs,insert_comm z y]⟩

end RingOn
end ProjectiveNine
