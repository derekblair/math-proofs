import MathProofs.HasseJump.ExpressionCutJoin

/-! # Realizing a partition with any prescribed names for its rows

Count one leaf per vertex. Each union costs at most one fork, a
square of links and a single scan of the palette for the paints.
-/

namespace HasseJump.Clique.Search.Cuts
open Finset Term

variable {V : Type} [DecidableEq V] [Fintype V] {G : V → V → Prop} [DecidableRel G]
  {k b : ℕ} {A B S : Finset V} {c g : V → Fin b}

def toll (b : ℕ) := b*b+b+1

structure Drawing (G : V → V → Prop) (S : Finset V) (c : V → Fin b)
    (t : Term V (Fin b)) : Prop where
  valid : t.Valid
  support : t.verts = S
  separate : Separated t
  colors : ∀ x ∈ S, t.color x = c x
  arcs : ∀ x ∈ S, ∀ y ∈ S, t.edge true x y ↔ G x y
  size : S.Nonempty → t.nodes + toll b ≤ S.card * (toll b+1)

theorem Drawing.join_shape {l r : Term V (Fin b)} (a : A.Nonempty) (d : B.Nonempty)
    (sep : Disjoint A B) (h : Banks G A B c)
    (hl : Drawing G A c l) (hr : Drawing G B c r)
    (f : Fin b → Fin b) (idem : ∀ i, f (f i) = f i)
    (name : ∀ x ∈ A ∪ B, f (c x) = g x) :
    ∃ t, Drawing G (A ∪ B) g t ∧
      ∃ ps, t = paints f (List.finRange b) (links ps (fork l r)) := by
  obtain ⟨ps,ne,len,arcs⟩ := h.rectangle sep
  rw [Fintype.card_fin] at len
  have valid : (fork l r).Valid := by
    refine ⟨hl.valid,hr.valid,?_⟩
    rw [hl.support,hr.support]
    exact fun _ hx => disjoint_left.mp sep hx
  have apart : Separated (fork l r) := by
    refine ⟨hl.separate,hr.separate,?_⟩
    rw [Apart,hl.support,hr.support]
    intro x hx y hy
    rw [hl.colors x hx,hr.colors y hy]
    exact h.apart x hx y hy
  have sameColor (x) (hx : x ∈ A ∪ B) : (fork l r).color x = c x := by
    rw [color,hl.support]
    split
    · exact hl.colors x (by assumption)
    · exact hr.colors x ((mem_union.mp hx).resolve_left (by assumption))
  have add := links_spec ps ne (fork l r) valid
  have paint := paints_spec f idem (List.finRange b) (by simp) _ add.valid
  refine ⟨paints f (List.finRange b) (links ps (fork l r)),⟨paint.valid,?_,
    (apart.links ps).paints f _,?_,?_,?_⟩,ps,rfl⟩
  · rw [paint.support,add.support,verts,hl.support,hr.support]
  · intro x hx
    rw [paint.colors,add.colors,sameColor x hx,name x hx]
  · intro x hx y hy
    rw [paint.arcs,add.arcs,sameColor x hx,sameColor y hy,arcs x hx y hy,
      edge,hl.support,hr.support]
    constructor
    · rintro ((⟨u,v,e⟩ | ⟨u,v,e⟩) | ⟨_,_,e⟩ | ⟨_,_,e⟩)
      · exact (hl.arcs x u y v).mp e
      · exact (hr.arcs x u y v).mp e
      · exact e
      · exact e
    · intro e
      rcases mem_union.mp hx with u | u <;> rcases mem_union.mp hy with v | v
      · exact .inl (.inl ⟨u,v,(hl.arcs x u y v).mpr e⟩)
      · exact .inr (.inl ⟨u,v,e⟩)
      · exact .inr (.inr ⟨u,v,e⟩)
      · exact .inl (.inr ⟨u,v,(hr.arcs x u y v).mpr e⟩)
  · intro _
    have n := nodes_paints f (List.finRange b) (links ps (fork l r))
    rw [List.length_finRange,nodes_links,nodes] at n
    rw [card_union_of_disjoint sep,Nat.add_mul]
    have bound : (paints f (List.finRange b) (links ps (fork l r))).nodes ≤
        l.nodes + r.nodes + toll b := by unfold toll; omega
    have left := hl.size a
    have right := hr.size d
    omega

theorem Drawing.join {l r : Term V (Fin b)} (a : A.Nonempty) (d : B.Nonempty)
    (sep : Disjoint A B) (h : Banks G A B c)
    (hl : Drawing G A c l) (hr : Drawing G B c r)
    (f : Fin b → Fin b) (idem : ∀ i, f (f i) = f i)
    (name : ∀ x ∈ A ∪ B, f (c x) = g x) :
    ∃ t, Drawing G (A ∪ B) g t := by
  obtain ⟨t,ok,_⟩ := Drawing.join_shape a d sep h hl hr f idem name
  exact ⟨t,ok⟩

theorem Plan.draw (p : Plan G k b S) (irr : ∀ x, ¬ G x x) (pos : 0 < b)
    (labels : Names G S g) : ∃ t, Drawing G S g t := by
  induction p generalizing g with
  | @base S small _ =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨v,hv⟩
    · exact ⟨.empty ⟨0,pos⟩,trivial,rfl,trivial,by simp,by simp,by simp⟩
    have eq : S = {v} := by
      ext x
      rw [mem_singleton]
      exact ⟨fun hx => card_le_one.mp small x hx v hv,fun e => e.symm ▸ hv⟩
    subst S
    refine ⟨.leaf v (g v),trivial,rfl,trivial,?_,?_,?_⟩
    · simp [color]
    · simp [edge,irr]
    · simp [nodes,Nat.add_comm]
  | @split A B _ _ a d sep _ joint il ir =>
    obtain ⟨c,l,r,ne⟩ := siblings G pos sep joint
    have raw : Banks G A B c := ⟨l,r,ne⟩
    obtain ⟨σ,f,idem,send⟩ := align _ _ _ (raw.coarsen labels)
    have banks := raw.rotate σ
    obtain ⟨u,hu⟩ := il banks.left
    obtain ⟨v,hv⟩ := ir banks.right
    exact Drawing.join a d sep banks hu hv f idem send

end HasseJump.Clique.Search.Cuts
