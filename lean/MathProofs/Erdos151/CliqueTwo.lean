import MathProofs.Erdos151.CliqueSpokes

/-! Joint restoration of adjacent centers. Each independent set
handles the maximal cliques at one center that avoid the other.
Shared cliques can be handled by the edge between the centers when
the two sets are disjoint, or directly by the chosen spokes. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G : SimpleGraph V} {x y : V} {I J : Finset V}

structure SideChoice (G : SimpleGraph V) (x y : V) (I : Finset V) : Prop where
  ind : Independent G I
  adj : ∀ v ∈ I, G.Adj x v
  out : y ∉ I
  hit : ∀ C : Finset V, G.IsClique (C : Set V) →
    (∀ z, (∀ w ∈ C, G.Adj z w) → z ∈ C) → x ∈ C → y ∉ C →
      ∃ v ∈ C, Lone G x v ∨ v ∈ I

namespace SideChoice

def Allowed (y : V) (I J : Finset V) (v : V) := v ∈ I ∨ v = y ∧ Disjoint I J

private theorem safe (s : SideChoice G x y I) {u v : V} (e : G.Adj u v)
    (a : Allowed y I J u) (b : Allowed y I J v)
    (c : u = y → Allowed x J I v) (d : v = y → Allowed x J I u)
    (ux : u ≠ x) (vx : v ≠ x) : False := by
  rcases a with i|⟨eq,dis⟩
  · rcases b with j|⟨eq,dis⟩
    · exact s.ind i j e
    exact disjoint_left.mp dis i ((d eq).resolve_right fun h => ux h.1)
  have j := (c eq).resolve_right fun h => vx h.1
  exact disjoint_left.mp dis (b.resolve_right fun h => e.ne (eq.trans h.1.symm)) j

def select (G : SimpleGraph V) (x y : V) (I J : Finset V) (u v : V) : Prop :=
  Lone G u v ∨ ((u = x → Allowed y I J v) ∧ (u = y → Allowed x J I v)) ∧
    ((v = x → Allowed y I J u) ∧ (v = y → Allowed x J I u))

private theorem at_left (s : SideChoice G x y I) (ne : x ≠ y) {v : V} (i : v ∈ I) :
    select G x y I J x v := by
  have e := s.adj v i
  exact Or.inr ⟨⟨fun _ => Or.inl i,fun a => (ne a).elim⟩,
    ⟨fun a => (e.ne a.symm).elim,fun a => (s.out (a ▸ i)).elim⟩⟩

private theorem at_right (s : SideChoice G y x J) (ne : x ≠ y) {v : V} (i : v ∈ J) :
    select G x y I J y v := by
  have e := s.adj v i
  exact Or.inr ⟨⟨fun a => (ne a.symm).elim,fun _ => Or.inl i⟩,
    ⟨fun a => (s.out (a ▸ i)).elim,fun a => (e.ne a.symm).elim⟩⟩

set_option maxHeartbeats 600000 in
theorem block (s : SideChoice G x y I) (t : SideChoice G y x J) (e : G.Adj x y)
    (both : Disjoint I J ∨ ∀ C : Finset V, G.IsClique (C : Set V) →
      (∀ z, (∀ w ∈ C, G.Adj z w) → z ∈ C) → x ∈ C → y ∈ C →
        ∃ v ∈ C, v ∈ I ∨ v ∈ J) : BlockChoice G {x,y} (select G x y I J) := by
  constructor
  · intro u v a
    exact Or.imp (lone_symm G) (fun h => ⟨h.2,h.1⟩) a
  · intro u v w i uv uw vw a b c
    have p := a.resolve_left fun l => l.2 ⟨w,uw,vw⟩
    have q := b.resolve_left fun l => l.2 ⟨v,uv,vw.symm⟩
    have r : v ∈ ({x,y} : Finset V) ∨ w ∈ ({x,y} : Finset V) →
        select G x y I J v w := fun m => c.resolve_right fun h => m.elim h.1 h.2
    have left (m : v ∈ ({x,y} : Finset V)) :=
      ((r (Or.inl m)).resolve_left fun l => l.2 ⟨u,uv.symm,uw.symm⟩).1
    have right (m : w ∈ ({x,y} : Finset V)) :=
      ((r (Or.inr m)).resolve_left fun l => l.2 ⟨u,uv.symm,uw.symm⟩).2
    rw [mem_insert,mem_singleton] at i
    rcases i with a|a
    · exact s.safe vw (p.1.1 a) (q.1.1 a)
        (fun f => (left (by simp [f])).2 f) (fun f => (right (by simp [f])).2 f)
        (fun f => uv.ne (a.trans f.symm)) (fun f => uw.ne (a.trans f.symm))
    exact t.safe vw (p.1.2 a) (q.1.2 a)
      (fun f => (left (by simp [f])).1 f) (fun f => (right (by simp [f])).1 f)
      (fun f => uv.ne (a.trans f.symm)) (fun f => uw.ne (a.trans f.symm))
  intro C _ clique maximal u m i
  have a : x ∈ ({x,y} : Finset V) := mem_insert_self _ _
  have b : y ∈ ({x,y} : Finset V) := by simp
  by_cases xc : x ∈ C
  · by_cases yc : y ∈ C
    · rcases both with dis|cover
      · refine ⟨x,xc,a,y,yc,e,Or.inr ?_⟩
        exact ⟨⟨fun _ => Or.inr ⟨rfl,dis⟩,fun h => (e.ne h).elim⟩,
          ⟨fun h => (e.ne h.symm).elim,fun _ => Or.inr ⟨rfl,dis.symm⟩⟩⟩
      obtain ⟨v,k,l|l⟩ := cover C clique maximal xc yc
      · exact ⟨x,xc,a,v,k,s.adj v l,s.at_left e.ne l⟩
      exact ⟨y,yc,b,v,k,t.adj v l,t.at_right e.ne l⟩
    obtain ⟨v,k,l|l⟩ := s.hit C clique maximal xc yc
    · exact ⟨x,xc,a,v,k,l.1,Or.inl l⟩
    exact ⟨x,xc,a,v,k,s.adj v l,s.at_left e.ne l⟩
  rw [mem_insert,mem_singleton] at i
  have yc : y ∈ C := (i.resolve_left fun h => xc (h ▸ m)) ▸ m
  obtain ⟨v,k,l|l⟩ := t.hit C clique maximal yc xc
  · exact ⟨y,yc,b,v,k,l.1,Or.inl l⟩
  exact ⟨y,yc,b,v,k,t.adj v l,t.at_right e.ne l⟩

end SideChoice
end Erdos151
