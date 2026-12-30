import MathProofs.HasseJump.ExpressionLocalAdaptive

/-! # A lower certificate from the distances between induced rows

At a fork where the two children each contain at most k marked vertices,
a repeated colour can distinguish neighbours only inside the corresponding
child. At distance 2k-2 any overlap forces two full palettes and a clique
of size k in each child. This is impossible on a Hasse diagram for k ≥ 3.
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
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 2*k-2 ≤ (differences G T x y).card

private theorem injective (hk : 3 ≤ k) (far : Far G T k) (h : t.Context false G)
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
  have := (far x ax y ay ne).trans ((card_le_card sub).trans small)
  omega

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

private theorem overlap (irr : ∀ x, ¬ G x x) (far : Far G T k)
    (h : (fork l r).Context false G)
    (a : (T ∩ l.verts).card ≤ k) (b : (T ∩ r.verts).card ≤ k)
    {x y : V} (hx : x ∈ T ∩ l.verts) (hy : y ∈ T ∩ r.verts)
    (eq : l.color x = r.color y) :
    (T ∩ l.verts).card = k ∧ (T ∩ r.verts).card = k ∧
      ∀ z ∈ T ∩ l.verts, z ≠ x → G x z := by
  obtain ⟨ax,bx⟩ := mem_inter.mp hx
  obtain ⟨ay,by'⟩ := mem_inter.mp hy
  have nx := h.valid.2.2 x bx
  have ny : y ∉ l.verts := fun e => h.valid.2.2 y e by'
  have ne : x ≠ y := fun e => nx (e.symm ▸ by')
  have mx : x ∈ (fork l r).verts := mem_union_left _ bx
  have my : y ∈ (fork l r).verts := mem_union_right _ by'
  have same : (fork l r).color x = (fork l r).color y := by
    simpa only [color,if_pos bx,if_neg ny] using eq
  have belongs {z : V} (u : G y z) (v : ¬ G x z) : z ∈ r.verts := by
    rcases present h my mx same.symm u v with p | q
    · exact (ny p.1).elim
    · exact q.2.1
  have sub : differences G T x y ⊆ (T ∩ l.verts).erase x ∪ (T ∩ r.verts).erase y := by
    intro z hz
    obtain ⟨m,u⟩ := mem_filter.mp hz
    rcases u with ⟨yes,no⟩ | ⟨yes,no⟩
    · have nz : z ≠ x := by rintro rfl; exact irr _ yes
      rcases present h mx my same yes no with p | q
      · exact mem_union_left _ (mem_erase.mpr ⟨nz,mem_inter.mpr ⟨m,p.2.1⟩⟩)
      · exact (nx q.1).elim
    · have nz : z ≠ y := by rintro rfl; exact irr _ yes
      exact mem_union_right _ (mem_erase.mpr ⟨nz,mem_inter.mpr ⟨m,belongs yes no⟩⟩)
  have low := far x ax y ay ne
  have top := card_union_le ((T ∩ l.verts).erase x) ((T ∩ r.verts).erase y)
  rw [card_erase_of_mem hx,card_erase_of_mem hy] at top
  have le := card_le_card sub
  have full := eq_of_subset_of_card_le sub (by omega)
  refine ⟨by omega,by omega,fun z hz zn => ?_⟩
  have hit : z ∈ differences G T x y :=
    by rw [full]; exact mem_union_left _ (mem_erase.mpr ⟨zn,hz⟩)
  rcases (mem_filter.mp hit).2 with yes | no
  · exact yes.1
  · exact (h.valid.2.2 z (mem_inter.mp hz).2 (belongs no.1 no.2)).elim

private theorem fork_bound (hk : 3 ≤ k) (irr : ∀ x, ¬ G x x)
    (tri : ∀ x y z, G x y → G y z → ¬ G x z) (far : Far G T k)
    (h : (fork l r).Context false G)
    (a : (T ∩ l.verts).card ≤ k) (b : (T ∩ r.verts).card ≤ k) :
    (T ∩ (fork l r).verts).card ≤ k := by
  have left := injective hk far h.left a
  have right := injective hk far h.right b
  have dis : Disjoint ((T ∩ l.verts).image l.color) ((T ∩ r.verts).image r.color) := by
    apply disjoint_left.mpr
    intro c u v
    obtain ⟨x,hx,hc⟩ := mem_image.mp u
    obtain ⟨y,hy,hd⟩ := mem_image.mp v
    have eq := hc.trans hd.symm
    obtain ⟨size,full,star⟩ := overlap irr far h a b hx hy eq
    have all : (T ∩ r.verts).image r.color = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_image_of_injOn right,full,card_univ,Fintype.card_fin]
    have many : 1 < ((T ∩ l.verts).erase x).card := by
      rw [card_erase_of_mem hx,size]
      omega
    obtain ⟨z,hz,w,hw,ne⟩ := one_lt_card.mp many
    obtain ⟨zn,zm⟩ := mem_erase.mp hz
    obtain ⟨wn,wm⟩ := mem_erase.mp hw
    have hit : l.color z ∈ (T ∩ r.verts).image r.color := by rw [all]; exact mem_univ _
    obtain ⟨j,hj,ej⟩ := mem_image.mp hit
    have zw := (overlap irr far h a b zm hj ej.symm).2.2 w wm ne.symm
    exact tri x z w (star z zm zn) zw (star w wm wn)
  rw [verts,inter_union_distrib_left]
  have bound := card_le_univ ((T ∩ l.verts).image l.color ∪ (T ∩ r.verts).image r.color)
  rw [card_union_of_disjoint dis,card_image_of_injOn left,card_image_of_injOn right,
    Fintype.card_fin] at bound
  exact (card_union_le _ _).trans bound

theorem support_bound (hk : 3 ≤ k) (irr : ∀ x, ¬ G x x)
    (tri : ∀ x y z, G x y → G y z → ¬ G x z) (far : Far G T k)
    (h : t.Context false G) : (T ∩ t.verts).card ≤ k := by
  induction t with
  | empty i => simp [verts]
  | leaf x i =>
    exact (card_le_card inter_subset_right).trans (by rw [verts,card_singleton]; omega)
  | paint i j t ih => exact ih h.paint
  | link i j t ih => exact ih h.link
  | fork l r il ir => exact fork_bound hk irr tri far h (il h.left) (ir h.right)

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
    (hk : 3 ≤ k) (many : k < S.card) (far : Far (target false p) S k) :
    k < width d p := by
  have le : width false p ≤ width d p := by
    cases d
    · exact le_rfl
    · exact (width_comparison p).1
  apply lt_of_lt_of_le _ le
  by_contra! small
  obtain ⟨u,ok⟩ := ((Profiles.original_spec false p).2.1 k).mpr small
  have bound := support_bound (T := S) (G := target false p) hk (Cuts.no_loop false p) (triangle p) far ok.context
  have sub : S ⊆ u.verts := fun x _ => ok.2.1 x
  rw [inter_eq_left.mpr sub] at bound
  exact many.not_ge bound

theorem exact_of_core (d : Bool) (e : ℕ) (p : Poset) {S : Finset (Fin p.code.N)}
    (hk : 3 ≤ k) (many : k < S.card) (far : Far (target false p) S k)
    (cap : (adaptive d e p).1 ≤ k+1) :
    (adaptive d e p).1 = width d p := by
  have lo := lower d p hk many far
  have hi := (adaptive_spec d e p).1
  omega

/-- The machine does not receive the marked set or any lower bound. -/
theorem certified_tapes (M : CostModel) (d : Bool) (e : ℕ) {A : Poset → Prop}
    (cert : ∀ p, A p → ∃ k, ∃ S : Finset (Fin p.code.N),
      3 ≤ k ∧ k < S.card ∧ Far (target false p) S k ∧ (adaptive d e p).1 ≤ k+1) :
    Exterior.Tapes M d A id := by
  obtain ⟨t,run,f,a,cost⟩ := LocalSupports.adaptive_time d e M
  refine ⟨adaptive d e,⟨t,run,f,a,fun p _ => cost p trivial⟩,fun p hp => ?_⟩
  obtain ⟨j,S,hj,many,far,cap⟩ := cert p hp
  exact ⟨_,(exact_of_core d e p hj many far cap).le,(adaptive_spec d e p).2.2⟩

end HasseJump.Clique.Search.Cores
