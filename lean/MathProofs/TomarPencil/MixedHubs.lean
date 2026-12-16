import MathProofs.TomarPencil.MixedFamilies

/-! A spread takes both arms of a corner together. This locates
the two kinds of tracks in an unnumbered packing. -/
namespace TomarPencil.TD.Skeleton.Selection
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton} {U : Finset P} {D : Finset (Finset P)} {o : P}
  {Q : S.Selection U D o} {l m : L} {R : Finset L} {F : Finset (Finset L)}

namespace Corner
variable {x e : P} (C : Q.Corner x e)

theorem arms (p : S.Packing U D o F) (r : R ∈ F) (a : C.Lft ∈ R ∨ C.Rgt ∈ R) :
    C.Lft ∈ R ∧ C.Rgt ∈ R ∧ (Q.pickup R).card = 2 := by
  classical
  obtain ⟨t,g,_,sub,_,sep,k,_,cover⟩ := p
  have j : (C.Lft,C.Rgt) ∈ Q.inside S.targets :=
    mem_filter.mpr ⟨C.edge,Q.mem_rows.mp C.lt,Q.mem_rows.mp C.rt⟩
  obtain ⟨B,s,h,d,_⟩ := cover Q _ j
  obtain ⟨u,v,_⟩ := TD.pair_iff.mp h
  have nonrow := (S.in_bundle Q.quad.u (Q.lines _ Q.i _ Q.quad.u).1 g).2.1
  have same (l) (i : l ∈ R) (n : l ∈ S.complete B) : R = B := by
    have ne : l ≠ t := fun eq => nonrow (eq ▸ (S.row_set (sub r)).1 i)
    exact sep R r B s (l,t) (TD.pair_iff.mpr ⟨mem_union_left _ i,k _ r,ne⟩)
      (TD.pair_iff.mpr ⟨n,k _ s,ne⟩)
  have eq : R = B := a.elim (fun i => same _ i u) (fun i => same _ i v)
  subst B
  exact ⟨complete_row u (Q.subset_rows C.lt),complete_row v (Q.subset_rows C.rt),d⟩

theorem lone (r : R ∈ S.candidates) (a : C.H ∈ R) : (Q.pickup R).card ≤ 1 := by
  have h := Q.overlap C.h C.common C.hx C.extra C.he
  rw [C.dx,C.de] at h
  apply card_le_one.mpr
  have eq (l) (i : l ∈ Q.pickup R) : C.H = l := by
    by_contra n
    obtain ⟨j,v,w,u,t⟩ := mem_filter.mp i
    have row : l ∈ Q.rows := Q.mem_rows.mpr ⟨(S.row_set r).1 j,t,v,w,u⟩
    have b : (C.H,l) ∈ S.targets := (mem_filter.mp r).2.2
      (TD.pair_iff.mpr ⟨mem_union_left _ a,mem_union_left _ j,n⟩)
    have z : 0 < (Q.partners C.H).card := card_pos.mpr ⟨l,mem_filter.mpr ⟨row,b⟩⟩
    omega
  exact fun i u j v => (eq i u).symm.trans (eq j v)

end Corner

namespace Layout
variable (A : Q.Layout)

theorem take_rows (p : S.Packing U D o F) (r : R ∈ F) (q : Q.Mixed)
    (h : 0 < (Q.pickup R).card) :
    ∃ x, ((Q.pickup R).card = 1 ∧ (A.cell x).H ∈ R) ∨
      ((Q.pickup R).card = 2 ∧ (A.cell x).Lft ∈ R ∧ (A.cell x).Rgt ∈ R) := by
  have sub : F ⊆ S.candidates := by obtain ⟨_,_,_,s,_⟩ := p; exact s
  obtain ⟨l,i⟩ := card_pos.mp h
  obtain ⟨j,v,w,u,t⟩ := mem_filter.mp i
  have row : l ∈ Q.rows := Q.mem_rows.mpr ⟨(S.row_set (sub r)).1 j,t,v,w,u⟩
  rw [← A.covers q] at row
  obtain ⟨x,_,s⟩ := mem_biUnion.mp row
  refine ⟨x,?_⟩
  simp only [Corner.triple,mem_insert,mem_singleton] at s
  rcases s with e|other
  · subst l
    exact .inl ⟨le_antisymm ((A.cell x).lone (sub r) j) h,j⟩
  have arm : (A.cell x).Lft ∈ R ∨ (A.cell x).Rgt ∈ R :=
    by rcases other with rfl|rfl <;> simp [j]
  obtain ⟨b,c,d⟩ := (A.cell x).arms p r arm
  exact .inr ⟨d,b,c⟩

end Layout

/-- Properties needed for spreading the labels across a cycle.
The layout can be chosen independently in each square. -/
def Located (Q : S.Selection U D o) (F : Finset (Finset L)) : Prop :=
  ∀ A : Q.Layout, ∀ R ∈ F,
    ((Q.pickup R).card = 1 → ∃ x, (A.cell x).H ∈ R) ∧
    ((Q.pickup R).card = 2 → ∃ x, (A.cell x).Lft ∈ R ∧ (A.cell x).Rgt ∈ R)

theorem located (p : S.Packing U D o F) (q : Q.ThreePairs) : Q.Located F := by
  intro A R r
  constructor
  · intro v
    obtain ⟨x,h⟩ := A.take_rows p r q.1 (by omega)
    rcases h with ⟨_,a⟩|⟨e,_⟩
    · exact ⟨x,a⟩
    omega
  intro v
  obtain ⟨x,h⟩ := A.take_rows p r q.1 (by omega)
  rcases h with ⟨e,_⟩|⟨_,a⟩
  · omega
  exact ⟨x,a⟩

def Families (Q : S.Selection U D o) (F : Finset (Finset L)) : Prop :=
  (Q.paired F).card = 3 ∧ (Q.rev.paired F).card = 3 ∧ (Q.remaining F).card = 3 ∧
  Q.cycle (fun M => M.Located F) ∧ Q.rev.cycle (fun M => M.Located F) ∧
  (∀ R ∈ Q.paired F, Q.cycle (fun M => (M.pickup R).card = 2)) ∧
  (∀ R ∈ Q.rev.paired F, Q.rev.cycle (fun M => (M.pickup R).card = 2)) ∧
  ∀ R ∈ Q.remaining F, Q.cycle (fun M => (M.pickup R).card = 1) ∧
    Q.rev.cycle (fun M => (M.pickup R).card = 1)

theorem families (p : S.Packing U D o F) (h : Q.cycle ThreePairs ∧ Q.rev.cycle ThreePairs) :
    Q.Families F := by
  have loc (M : S.Selection U D o) (j : M.cycle ThreePairs) : M.cycle (fun N => N.Located F) :=
    ⟨located p j.1,located p j.2.1,located p j.2.2⟩
  have pair (M : S.Selection U D o) (R) (r : R ∈ M.paired F) :
      M.cycle (fun N => (N.pickup R).card = 2) := by
    obtain ⟨_,_,_,sub,_⟩ := p
    obtain ⟨i,k⟩ := mem_filter.mp r
    have j := M.double_turn (sub i) k.ge
    exact ⟨k,j,M.turn.double_turn (sub i) j.ge⟩
  exact ⟨Q.paired_count p h.1.1,Q.rev.paired_count p h.2.1,Q.remaining_count p h.1.1 h.2.1,
    loc _ h.1,loc _ h.2,pair _,pair _,fun _ r => Q.singles p r⟩

end TomarPencil.TD.Skeleton.Selection
