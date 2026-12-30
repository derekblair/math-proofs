import MathProofs.HasseJump.ExpressionLocalAdaptive

/-! # A lower certificate from the distances between induced rows

At a fork where the two children each contain at most k marked vertices,
a repeated colour can distinguish neighbours only inside the corresponding
child. More than k differences force a second pair within the first
difference set. Triangle-freeness makes the two difference sets disjoint.
-/

namespace HasseJump.Clique.Search.Cores
open HasseTreedepth Param Finset Term
open Profiles (target width)
open LocalSupports (adaptive adaptive_spec)

variable {V : Type} [DecidableEq V] {k : ℕ}
  {G : V → V → Prop} [DecidableRel G] {T : Finset V}
  {t l r : Term V (Fin k)}

def differences (G : V → V → Prop) [DecidableRel G] (T : Finset V) (x y : V) :=
  T.filter fun z => (G x z ∧ ¬ G y z) ∨ (G y z ∧ ¬ G x z)

def Far (G : V → V → Prop) [DecidableRel G] (T : Finset V) (k : ℕ) :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → k < (differences G T x y).card

def row (G : V → V → Prop) [DecidableRel G] (T : Finset V) (x : V) :=
  T.filter (G x)

/-- Minimum degree and maximum codegree, both measured within the marks. -/
theorem far_of_codegree {a c : ℕ}
    (deg : ∀ x ∈ T, a ≤ (row G T x).card)
    (common : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (row G T x ∩ row G T y).card ≤ c)
    (sep : k + 2*c < 2*a) : Far G T k := by
  intro x hx y hy ne
  have sub : (row G T x ∪ row G T y) \ (row G T x ∩ row G T y) ⊆ differences G T x y := by
    intro z hz
    obtain ⟨yes,no⟩ := mem_sdiff.mp hz
    rcases mem_union.mp yes with u | v
    · obtain ⟨m,h⟩ := mem_filter.mp u
      exact mem_filter.mpr ⟨m,.inl ⟨h,fun g => no (mem_inter.mpr ⟨u,mem_filter.mpr ⟨m,g⟩⟩)⟩⟩
    · obtain ⟨m,h⟩ := mem_filter.mp v
      exact mem_filter.mpr ⟨m,.inr ⟨h,fun g => no (mem_inter.mpr ⟨mem_filter.mpr ⟨m,g⟩,v⟩)⟩⟩
  apply lt_of_lt_of_le _ (card_le_card sub)
  rw [card_sdiff_of_subset (fun z hz => mem_union_left _ (mem_inter.mp hz).1)]
  have count := card_union_add_card_inter (row G T x) (row G T y)
  have cx := deg x hx
  have cy := deg y hy
  have bound := common x hx y hy ne
  omega

private theorem injective (far : Far G T k) (h : t.Context false G)
    (small : (T ∩ t.verts).card ≤ k) : Set.InjOn t.color ↑(T ∩ t.verts) := by
  intro x hx y hy eq
  obtain ⟨ax,bx⟩ := mem_inter.mp hx
  obtain ⟨ay,by'⟩ := mem_inter.mp hy
  by_contra ne
  have sub : differences G T x y ⊆ T ∩ t.verts := by
    intro z hz
    obtain ⟨m,u⟩ := mem_filter.mp hz
    refine mem_inter.mpr ⟨m,?_⟩
    by_contra out
    have eqv := (h.outside x bx y by' eq z out).1
    rcases u with ⟨a,b⟩ | ⟨a,b⟩
    · exact b (eqv.mp a)
    · exact b (eqv.mpr a)
  exact (far x ax y ay ne).not_ge ((card_le_card sub).trans small)

omit [DecidableRel G] in
private theorem present (h : t.Context false G) {x y z : V}
    (hx : x ∈ t.verts) (hy : y ∈ t.verts) (eq : t.color x = t.color y)
    (yes : G x z) (no : ¬ G y z) : t.edge false x z := by
  by_cases m : z ∈ t.verts
  · obtain ⟨F,f⟩ := h.inside
    rcases (f x hx z m).mp yes with a | b
    · exact a
    · rw [eq] at b
      exact False.elim (no ((f y hy z m).mpr (.inr b)))
  · exact False.elim (no ((h.outside x hx y hy eq z m).1.mp yes))

private theorem collision (far : Far G T k) (h : (fork l r).Context false G)
    (a : (T ∩ l.verts).card ≤ k) (b : (T ∩ r.verts).card ≤ k)
    {S : Finset V} (sub : S ⊆ T ∩ (fork l r).verts) (large : k < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ∈ l.verts ∧ y ∈ r.verts ∧
      (fork l r).color x = (fork l r).color y := by
  have low : (univ : Finset (Fin k)).card < S.card := by
    rwa [card_univ,Fintype.card_fin]
  obtain ⟨x,hx,y,hy,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := (fork l r).color) low (fun _ _ => mem_univ _)
  obtain ⟨tx,mx⟩ := mem_inter.mp (sub hx)
  obtain ⟨ty,my⟩ := mem_inter.mp (sub hy)
  rcases mem_union.mp mx with lx | rx <;> rcases mem_union.mp my with ly | ry
  · rw [color,ite_eq_left lx,color,ite_eq_left ly] at eq
    exact (ne (injective far h.left a (mem_inter.mpr ⟨tx,lx⟩) (mem_inter.mpr ⟨ty,ly⟩) eq)).elim
  · exact ⟨x,hx,y,hy,lx,ry,eq⟩
  · exact ⟨y,hy,x,hx,ly,rx,eq.symm⟩
  · have lx : x ∉ l.verts := fun m => h.valid.2.2 x m rx
    have ly : y ∉ l.verts := fun m => h.valid.2.2 y m ry
    rw [color,ite_eq_right lx,color,ite_eq_right ly] at eq
    exact (ne (injective far h.right b (mem_inter.mpr ⟨tx,rx⟩) (mem_inter.mpr ⟨ty,ry⟩) eq)).elim

private theorem side (h : (fork l r).Context false G)
    {x y z : V} (hx : x ∈ l.verts) (hy : y ∈ r.verts)
    (eq : (fork l r).color x = (fork l r).color y) (m : z ∈ differences G T x y) :
    (z ∈ l.verts ∧ G x z) ∨ (z ∈ r.verts ∧ G y z) := by
  have mx : x ∈ (fork l r).verts := mem_union_left _ hx
  have my : y ∈ (fork l r).verts := mem_union_right _ hy
  rcases (mem_filter.mp m).2 with ⟨yes,no⟩ | ⟨yes,no⟩
  · rcases present h mx my eq yes no with u | v
    · exact .inl ⟨u.2.1,yes⟩
    · exact (h.valid.2.2 x hx v.1).elim
  · rcases present h my mx eq.symm yes no with u | v
    · exact (h.valid.2.2 y u.1 hy).elim
    · exact .inr ⟨v.2.1,yes⟩

private theorem fork_bound (tri : ∀ x y z, G x y → G y z → ¬ G x z) (far : Far G T k)
    (h : (fork l r).Context false G)
    (a : (T ∩ l.verts).card ≤ k) (b : (T ∩ r.verts).card ≤ k) :
    (T ∩ (fork l r).verts).card ≤ k := by
  by_contra! large
  have inside {x y : V} (hx : x ∈ l.verts) (hy : y ∈ r.verts)
      (eq : (fork l r).color x = (fork l r).color y) :
      differences G T x y ⊆ T ∩ (fork l r).verts := by
    intro z hz
    refine mem_inter.mpr ⟨(mem_filter.mp hz).1,?_⟩
    exact mem_union.mpr ((side h hx hy eq hz).imp And.left And.left)
  obtain ⟨x,hx,y,hy,lx,ry,eq⟩ := collision far h a b (Finset.Subset.refl _) large
  have big := far x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
    (fun e => h.valid.2.2 x lx (e.symm ▸ ry))
  obtain ⟨z,hz,w,hw,lz,rw',eq'⟩ := collision far h a b (inside lx ry eq) big
  have more := far z (mem_filter.mp hz).1 w (mem_filter.mp hw).1
    (fun e => h.valid.2.2 z lz (e.symm ▸ rw'))
  have xz : G x z := ((side h lx ry eq hz).resolve_right
    (fun t => h.valid.2.2 z lz t.1)).2
  have yw : G y w := ((side h lx ry eq hw).resolve_left
    (fun t => h.valid.2.2 w t.1 rw')).2
  have dis : Disjoint (differences G T x y) (differences G T z w) := by
    apply disjoint_left.mpr
    intro v u m
    rcases side h lx ry eq u with i | i <;> rcases side h lz rw' eq' m with j | j
    · exact tri x z v xz j.2 i.2
    · exact h.valid.2.2 v i.1 j.1
    · exact h.valid.2.2 v j.1 i.1
    · exact tri y w v yw j.2 i.2
  have sum := card_le_card (union_subset (inside lx ry eq) (inside lz rw' eq'))
  rw [card_union_of_disjoint dis,verts,inter_union_distrib_left] at sum
  exact (Nat.add_lt_add big more).not_ge
    ((sum.trans (card_union_le _ _)).trans (Nat.add_le_add a b))

theorem support_bound (tri : ∀ x y z, G x y → G y z → ¬ G x z) (far : Far G T k)
    (h : t.Context false G) : (T ∩ t.verts).card ≤ k := by
  induction t with
  | empty i => simp [verts]
  | leaf x i =>
    have pos := i.isLt
    exact (card_le_card inter_subset_right).trans (by rw [verts,card_singleton]; omega)
  | paint i j t ih => exact ih h.paint
  | link i j t ih => exact ih h.link
  | fork l r il ir => exact fork_bound tri far h (il h.left) (ir h.right)

private theorem triangle (p : Poset) (a b c : Fin p.code.N)
    (ab : HasseAdj p.code.rel a b) (bc : HasseAdj p.code.rel b c) :
    ¬ HasseAdj p.code.rel a c := by
  have chain (x y z) (l : Covers p.code.rel x y) (r : Covers p.code.rel y z)
      (e : HasseAdj p.code.rel x z) : False := by
    rcases e with xz | zx
    · exact xz.2 y l.1 r.1
    exact p.isPoset.irrefl x (p.isPoset.trans x z x (p.isPoset.trans x y z l.1 r.1) zx.1)
  intro ac
  rcases ab with u | u <;> rcases bc with v | v
  · exact chain _ _ _ u v ac
  · rcases ac with e | e
    · exact chain _ _ _ e v (.inl u)
    exact chain _ _ _ e u (.inl v)
  · rcases ac with e | e
    · exact chain _ _ _ u e (.inl v)
    exact chain _ _ _ v e (.inl u)
  exact chain _ _ _ v u (Or.symm ac)

theorem lower (d : Bool) (p : Poset) {S : Finset (Fin p.code.N)}
    (many : k < S.card) (far : Far (target false p) S k) :
    k < width d p := by
  have le : width false p ≤ width d p := by
    cases d
    · exact le_rfl
    · exact (width_comparison p).1
  apply lt_of_lt_of_le _ le
  by_contra! small
  obtain ⟨u,ok⟩ := ((Profiles.original_spec false p).2.1 k).mpr small
  have bound := support_bound (T := S) (G := target false p) (triangle p) far ok.context
  have sub : S ⊆ u.verts := fun x _ => ok.2.1 x
  rw [inter_eq_left.mpr sub] at bound
  exact many.not_ge bound

theorem exact_of_core (d : Bool) (e : ℕ) (p : Poset) {S : Finset (Fin p.code.N)}
    (many : k < S.card) (far : Far (target false p) S k)
    (cap : (adaptive d e p).1 ≤ k+1) :
    (adaptive d e p).1 = width d p := by
  have lo := lower d p many far
  have hi := (adaptive_spec d e p).1
  omega

/-- The machine does not receive the marked set or any lower bound. -/
theorem certified_tapes (M : CostModel) (d : Bool) (e : ℕ) {A : Poset → Prop}
    (cert : ∀ p, A p → ∃ k, ∃ S : Finset (Fin p.code.N),
      k < S.card ∧ Far (target false p) S k ∧ (adaptive d e p).1 ≤ k+1) :
    Exterior.Tapes M d A id := by
  obtain ⟨t,run,f,a,cost⟩ := LocalSupports.adaptive_time d e M
  refine ⟨adaptive d e,⟨t,run,f,a,fun p _ => cost p trivial⟩,fun p hp => ?_⟩
  obtain ⟨j,S,many,far,cap⟩ := cert p hp
  exact ⟨_,(exact_of_core d e p many far cap).le,(adaptive_spec d e p).2.2⟩

end HasseJump.Clique.Search.Cores
