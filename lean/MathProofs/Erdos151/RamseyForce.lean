import MathProofs.Erdos151.RamseyRim

/-! Given an independent set outside two matched groups, a maximum
size bound forces one matching edge with both ends seeing the set. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G : SimpleGraph V} {S P Q I : Finset V} {x y v w : V}

theorem Thin.force_pair {k : ℕ} (h : Thin G S k)
    (s : P ⊆ S) (t : Q ⊆ S) (u : I ⊆ S) (a : Independent G P)
    (b : Independent G Q) (c : Independent G I)
    (st : Disjoint P Q) (su : Disjoint P I) (tu : Disjoint Q I)
    (p : Paired G P Q) (q : Paired G Q P) (many : k < P.card + I.card) :
    ∃ i ∈ P, ∃ j ∈ Q, G.Adj i j ∧ (∃ x ∈ I, G.Adj x i) ∧ (∃ y ∈ I, G.Adj y j) := by
  by_contra! bad
  let A := P.filter fun i => ∀ x ∈ I, ¬ G.Adj x i
  let B := Q.filter fun j => ∃ i ∈ P \ A, G.Adj i j
  have ap : A ⊆ P := filter_subset _ _
  have bq : B ⊆ Q := filter_subset _ _
  have matchB {j} (m : j ∈ B) : ∃ i ∈ P \ A, G.Adj i j := (mem_filter.mp m).2
  have other {i} (m : i ∈ P \ A) : ∃ x ∈ I, G.Adj x i := by
    by_contra! none
    exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,none⟩)
  have ab (i) (r : i ∈ A) (j) (d : j ∈ B) (e : G.Adj i j) : False := by
    obtain ⟨z,f,g⟩ := matchB d
    exact (mem_sdiff.mp f).2 ((q.eq (bq d) (ap r) (mem_sdiff.mp f).1 e.symm g.symm) ▸ r)
  have ind : Independent G (A ∪ B ∪ I) := by
    apply ((a.subset ap).combine (b.subset bq) ab).combine c
    intro i m y l e
    rcases mem_union.mp m with r|r
    · exact (mem_filter.mp r).2 y l e.symm
    obtain ⟨z,f,g⟩ := matchB r
    obtain ⟨x,lx,ex⟩ := other f
    exact bad _ (mem_sdiff.mp f).1 _ (bq r) g ⟨x,lx,ex⟩ y l e.symm
  have low := sum_le_sum (s := P \ A) (f := fun _ => 1)
    (g := fun i => (neighborsIn G B i).card) (fun i m => by
      obtain ⟨j,l,e⟩ := p.next (mem_sdiff.mp m).1
      exact card_pos.mpr ⟨j,mem_neighbors.mpr ⟨mem_filter.mpr ⟨l,i,m,e⟩,e⟩⟩)
  have high := sum_le_sum (s := B) (fun j m => (card_le_card
    (filter_subset_filter (G.Adj j) (show P \ A ⊆ P from sdiff_subset))).trans (q j (bq m)).le)
  rw [sum_const,smul_eq_mul,mul_one,incidence_flip,card_sdiff_of_subset ap] at low
  rw [sum_const,smul_eq_mul,mul_one] at high
  change (∑ j ∈ B, (neighborsIn G (P \ A) j).card) ≤ B.card at high
  have cnt := h.cap _ (union_subset (union_subset (ap.trans s) (bq.trans t)) u) ind
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨su.mono_left ap,tu.mono_left bq⟩),
    card_union_of_disjoint ((st.mono_left ap).mono_right bq)] at cnt
  omega

structure Opp (G : SimpleGraph V) (S : Finset V) (v w : V) : Prop where
  left : v ∈ tops G S
  right : w ∈ tops G S
  ne : v ≠ w
  no : ¬ G.Adj v w

theorem Opp.flip (p : Opp G S v w) : Opp G S w v :=
  ⟨p.right,p.left,p.ne.symm,fun e => p.no e.symm⟩

variable [Fintype V]

theorem Floor20.paired (h : Floor20 G S) (p : Opp G S v w) :
    Paired G (cluster G S v) (cluster G S w) :=
  fun _ m => h.matching p.left p.right p.ne p.no m

theorem Floor20.mate (h : Floor20 G S) (u : v ∈ tops G S) : ∃ w, Opp G S v w := by
  obtain ⟨w,t,n,e⟩ := h.across u
  exact ⟨w,u,t,n.symm,e⟩


structure Gap (G : SimpleGraph V) (S : Finset V) (x y : V) : Prop where
  left : x ∈ middle G S
  right : y ∈ middle G S
  ne : x ≠ y
  no : ¬ G.Adj x y

omit [Fintype V] in
theorem Gap.flip (p : Gap G S x y) : Gap G S y x :=
  ⟨p.right,p.left,p.ne.symm,fun e => p.no e.symm⟩

omit [Fintype V] in
theorem opposed_off {a : V} (u : a ∈ tops G S) (t : v ∈ tops G S)
    (d : a ≠ v) (m : x ∈ cluster G S v)
    (only : (neighborsIn G (tops G S) x).card ≤ 1) :
    x ≠ a ∧ ¬ G.Adj a x := by
  obtain ⟨_,e,dx⟩ := mem_cluster.mp m
  have := (mem_filter.mp u).2
  exact ⟨by rintro rfl; omega,fun g => d (card_le_one_iff.mp only
    (mem_neighbors.mpr ⟨u,g.symm⟩) (mem_neighbors.mpr ⟨t,e.symm⟩))⟩

theorem Floor20.off {a : V} (h : Floor20 G S) (u : a ∈ tops G S) (t : v ∈ tops G S)
    (d : a ≠ v) (m : x ∈ cluster G S v) : x ≠ a ∧ ¬ G.Adj a x :=
  opposed_off u t d m (h.degree_low (mem_cluster.mp m).1 (mem_cluster.mp m).2.2)

theorem Floor20.side (h : Floor20 G S) (p : Opp G S v w) :
    Thin G (middle G S ∪ (cluster G S v ∪ cluster G S w)) 4 := by
  obtain ⟨a,u,b,t,ne,no,av,aw,bv,bw,_⟩ := h.others p.left p.right p.ne p.no
  have ma := (mem_filter.mp u).1
  have mb := (mem_filter.mp t).1
  have mb' : b ∈ dual G S a := mem_dual.mpr ⟨mb,ne.symm,no⟩
  apply ((h.thin.away ma).away mb').restrict
  have per {z} (m : z ∈ middle G S ∪ (cluster G S v ∪ cluster G S w))
      {j} (r : j ∈ tops G S) (jv : j ≠ v) (jw : j ≠ w) :
      z ∈ S ∧ z ≠ j ∧ ¬ G.Adj j z := by
    rcases mem_union.mp m with l|l
    · have k := h.middle_info l
      exact ⟨k.1,fun e => (mem_middle.mp l).2.1 (e.symm ▸ r),k.2.2 _ r⟩
    rcases mem_union.mp l with f|f
    · exact ⟨cluster_sub _ _ _ f,h.off r p.left jv f⟩
    exact ⟨cluster_sub _ _ _ f,h.off r p.right jw f⟩
  intro z m
  exact mem_dual.mpr ⟨mem_dual.mpr (per m u av aw),(per m t bv bw).2⟩

omit [Fintype V] in
theorem cluster_middle (u : v ∈ tops G S) : Disjoint (cluster G S v) (middle G S) :=
  disjoint_left.mpr fun _ a b => (mem_middle.mp b).2.2 (mem_biUnion.mpr ⟨v,u,a⟩)

def Bridge (G : SimpleGraph V) (S : Finset V) (v w x y : V) :=
  ∃ i ∈ cluster G S v, ∃ j ∈ cluster G S w, G.Adj i j ∧ G.Adj x i ∧ G.Adj y j

theorem Floor20.bridge (h : Floor20 G S) (p : Opp G S v w) (g : Gap G S x y) :
    Bridge G S v w x y ∨ Bridge G S w v x y := by
  have sub : ({x,y} : Finset V) ⊆ middle G S :=
    insert_subset g.left (singleton_subset_iff.mpr g.right)
  have ind : Independent G {x,y} := by
    intro i j a b e
    simp only [mem_insert,mem_singleton] at a b
    rcases a with rfl|rfl <;> rcases b with rfl|rfl
    · exact e.ne rfl
    · exact g.no e
    · exact g.no e.symm
    · exact e.ne rfl
  obtain ⟨i,a,j,b,e,⟨z,sz,f⟩,⟨t,st,k⟩⟩ := (h.side p).force_pair
    (subset_union_left.trans subset_union_right) (subset_union_right.trans subset_union_right)
    (sub.trans subset_union_left) (h.ind p.left) (h.ind p.right) ind
    (h.dis p.left p.right p.ne) ((cluster_middle p.left).mono_right sub)
    ((cluster_middle p.right).mono_right sub) (h.paired p) (h.paired p.flip)
    (by rw [h.ring_size p.left,card_pair_eq_two_iff.mpr g.ne]; decide)
  simp only [mem_insert,mem_singleton] at sz st
  rcases sz with rfl|rfl <;> rcases st with rfl|rfl
  · exact (h.thin.tf (h.middle_info g.left).1 (cluster_sub _ _ _ a)
      (cluster_sub _ _ _ b) f k e).elim
  · exact .inl ⟨i,a,j,b,e,f,k⟩
  · exact .inr ⟨j,b,i,a,e.symm,k,f⟩
  · exact (h.thin.tf (h.middle_info g.right).1 (cluster_sub _ _ _ a)
      (cluster_sub _ _ _ b) f k e).elim

end Erdos151
