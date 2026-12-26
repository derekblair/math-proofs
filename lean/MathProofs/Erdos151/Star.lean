import MathProofs.Erdos151.WheelPaint

/-! Order-independent bounds on the cost of two or three anchors. The center keeps an independent set.
Each leaf keeps its own independent pair outside the center's star. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c v x y z : V}

/-- A pair costs at most 15 vertices and retains two core neighbors of u.
A three-anchor star costs at most 22 and keeps a core neighbor of its center. -/
inductive CutPlan (G F : SimpleGraph V) : Prop where
  | pair (u v z : V) (R : Finset V) (e : F.Adj u v) (l : Legal G {u,v} R)
      (hz : z ∈ R) (f : F.Adj u z) (other : ∃ w ∈ R, F.Adj u w ∧ z ≠ w)
      (size : Fintype.card V ≤ R.card + 15) : CutPlan G F
  | star (A R : Finset V) (a : A.card = 3) (l : Legal G A R)
      (keep : ∃ x ∈ A, ∃ z ∈ R, F.Adj x z)
      (size : Fintype.card V ≤ R.card + 22) : CutPlan G F

/-- Keep the actual star, including the origin of every surviving
neighbor of either leaf. This makes a later change of the two leaf
sets possible without repeating the mixed-link argument. -/
inductive DetailedPlan (G F : SimpleGraph V) : Prop where
  | pair (u v z : V) (R : Finset V) (e : F.Adj u v) (l : Legal G {u,v} R)
      (hz : z ∈ R) (f : F.Adj u z) (other : ∃ w ∈ R, F.Adj u w ∧ z ≠ w)
      (size : Fintype.card V ≤ R.card + 15) : DetailedPlan G F
  | star (b a c z : V) (R : Finset V) (ba : F.Adj b a) (bc : F.Adj b c) (ac : a ≠ c)
      (l : Legal G {b,a,c} R) (m : z ∈ R) (bz : F.Adj b z)
      (left : ∀ w ∈ R, G.Adj a w → F.Adj a w)
      (right : ∀ w ∈ R, G.Adj c w → F.Adj c w)
      (size : Fintype.card V ≤ R.card + 22) : DetailedPlan G F

theorem DetailedPlan.forget (p : DetailedPlan G F) : CutPlan G F := by
  cases p with
  | pair u v w R e l m f other size => exact .pair u v w R e l m f other size
  | star u v w r R uv uw vw l m f _ _ size =>
    exact .star {u,v,w} R (triple_card uv.ne uw.ne vw) l
      ⟨u,mem_insert_self _ _,r,m,f⟩ size

structure Tight (G F : SimpleGraph V) : Prop where
  hk : G.CliqueFree 4
  bd : Bounded G
  core : Core G F
  no : ¬ DetailedPlan G F

def N (G : SimpleGraph V) (b : V) := neighborsIn G univ b
def shared (F : SimpleGraph V) (b v : V) := N F b ∩ N F v

theorem mem_N : a ∈ N F b ↔ F.Adj b a := by simp [N,mem_neighbors]
theorem mem_shared : a ∈ shared F b v ↔ F.Adj b a ∧ F.Adj v a := by
  simp only [shared,mem_inter,mem_N]

theorem shared_size (F : SimpleGraph V) (b v : V) :
    (shared F b v).card = codegree F b v := (common_count _ _ _).symm
theorem shared_comm (F : SimpleGraph V) (b v : V) :
    shared F b v = shared F v b := inter_comm _ _
theorem codeg_comm (F : SimpleGraph V) (b v : V) :
    codegree F b v = codegree F v b := by
  rw [← shared_size,← shared_size,shared_comm]

theorem cut_pair_of_pool (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (e : F.Adj b v) {J : Finset V} (j : J ⊆ pool G F univ b v)
    (ij : Independent G J) (large : 2 ≤ J.card) (cheap : 7 ≤ J.card + codegree G b v) :
    DetailedPlan G F := by
  have supp : ∀ ⦃u w⦄, F.Adj u w → u ∈ (univ : Finset V) := fun _ _ _ => mem_univ _
  obtain ⟨K,k,kn,ik⟩ := pool_pair core hk supp e.symm
  obtain ⟨R,_,l,n,js,_⟩ := pair_details core supp e j k ij ik
  obtain ⟨z,m,w,p,ne⟩ := one_lt_card.mp large
  have f (x) (t : x ∈ J) := (mem_neighbors.mp (mem_sdiff.mp (mem_erase.mp (j t)).2).1).2
  rw [card_univ,← common_count] at n
  have := bd b
  have := bd v
  exact .pair b v z R e l (js m) (f z m) ⟨w,js p,f w p,ne⟩ (by omega)

theorem Tight.cap (t : Tight G F) (e : F.Adj b v) : codegree G b v ≤ 4 :=
  by
    by_contra! high
    have supp : ∀ ⦃u w⦄, F.Adj u w → u ∈ (univ : Finset V) := fun _ _ _ => mem_univ _
    obtain ⟨J,j,n,ij⟩ := pool_pair t.core t.hk supp e
    exact t.no (cut_pair_of_pool t.core t.hk t.bd e j ij n.ge (by omega))

theorem Tight.range (t : Tight G F) (e : F.Adj b v) :
    2 ≤ codegree F b v ∧ codegree F b v ≤ 4 :=
  ⟨t.core.codegree_two e,(t.core.host_codegree b v).trans (t.cap e)⟩

theorem Tight.ind (t : Tight G F) (bv : F.Adj b v) : Independent G (shared F b v) := by
  intro i j hi hj
  obtain ⟨bi,vi⟩ := mem_shared.mp hi
  obtain ⟨bj,vj⟩ := mem_shared.mp hj
  have e := t.core.1 bv
  exact (neighborhood_free G t.hk univ b).1 (mem_N.mpr e) (mem_N.mpr (t.core.1 bi))
      (mem_N.mpr (t.core.1 bj)) (t.core.1 vi) (t.core.1 vj)

def wing (G : SimpleGraph V) (b a : V) (K : Finset V) :=
  insert a (((N G a \ N G b).erase b) \ K)

theorem wing_cost (t : Tight G F) (ba : F.Adj b a)
    {K : Finset V} (k : K ⊆ pool G F univ a b) (sz : K.card = 2) :
    (wing G b a K).card + codegree G b a ≤ 10 := by
  have sub : K ⊆ (N G a \ N G b).erase b := by
    intro i h
    obtain ⟨ne,r⟩ := mem_erase.mp (k h)
    obtain ⟨m,n⟩ := mem_sdiff.mp r
    exact mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨mem_N.mpr (t.core.1 (mem_N.mp m)),n⟩⟩
  have nb : b ∈ N G a \ N G b := mem_sdiff.mpr
    ⟨mem_N.mpr (t.core.1 ba.symm),fun m => (mem_N.mp m).ne rfl⟩
  have size := card_le_card sub
  have d : (N G a).card ≤ 12 := t.bd a
  have c := card_sdiff_add_card_inter (N G a) (N G b)
  change _ + (shared G a b).card = _ at c
  rw [shared_size,codeg_comm] at c
  unfold wing
  apply le_trans (Nat.add_le_add_right (card_insert_le _ _) _)
  rw [card_sdiff_of_subset sub,card_erase_of_mem nb]
  rw [card_erase_of_mem nb] at size
  omega

theorem wing_neighbors {K J U : Finset V}
    (ja : a ∈ J) (ij : Independent G J) (keep : neighborsIn G U b ⊆ J)
    (cut : ∀ z ∈ U, z ∈ wing G b a K → z = a) :
    neighborsIn G U a ⊆ insert b K := by
  intro z h
  obtain ⟨m,az⟩ := mem_neighbors.mp h
  by_cases eq : z = b
  · exact mem_insert.mpr (.inl eq)
  have miss : z ∉ N G b := fun q => ij ja (keep (mem_neighbors.mpr ⟨m,mem_N.mp q⟩)) az
  exact mem_insert_of_mem (Classical.byContradiction fun n =>
    az.ne.symm (cut z m (mem_insert_of_mem (mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨eq,mem_sdiff.mpr ⟨mem_N.mpr az,miss⟩⟩,n⟩))))

theorem wing_legal (t : Tight G F) (ba : F.Adj b a)
    {K J U : Finset V} (k : K ⊆ pool G F univ a b) (ik : Independent G K)
    (ja : a ∈ J) (ij : Independent G J) (keep : neighborsIn G U b ⊆ J)
    (cut : ∀ z ∈ U, z ∈ wing G b a K → z = a) :
    (∀ z ∈ U, ¬ Lone G a z) ∧ Independent G (neighborsIn G U a) := by
  have sub := wing_neighbors ja ij keep cut
  refine ⟨?_,(ik.insert_of (b := b) (fun _ h e =>
    (mem_sdiff.mp (mem_erase.mp (k h)).2).2 (mem_N.mpr e))).subset sub⟩
  intro z hz l
  rcases mem_insert.mp (sub (mem_neighbors.mpr ⟨hz,l.1⟩)) with rfl|h
  · exact t.core.not_lone ba.symm l
  · exact t.core.not_lone (mem_N.mp (mem_sdiff.mp (mem_erase.mp (k h)).2).1) l

set_option maxHeartbeats 800000 in
theorem Tight.star (t : Tight G F) {J K L : Finset V}
    (j : J ⊆ N F b) (ij : Independent G J) (ja : a ∈ J) (jc : c ∈ J)
    (ac : a ≠ c) (k : K ⊆ pool G F univ a b) (ik : Independent G K)
    (kn : K.card = 2) (l : L ⊆ pool G F univ c b) (il : Independent G L)
    (ln : L.card = 2) (large : 3 ≤ J.card) :
    J.card + codegree G b a + codegree G b c +
      (wing G b a K ∩ wing G b c L).card ≤ 10 := by
  let B := insert b (N G b \ J)
  let A : Finset V := {b,a,c}
  let D := B ∪ (wing G b a K ∪ wing G b c L)
  let R := univ \ D
  let U := A ∪ R
  have ba := mem_N.mp (j ja)
  have bc := mem_N.mp (j jc)
  have adj : J ⊆ N G b := fun _ h => mem_N.mpr (t.core.1 (mem_N.mp (j h)))
  have keep : neighborsIn G U b ⊆ J := by
    intro z h
    obtain ⟨m,bz⟩ := mem_neighbors.mp h
    rcases mem_union.mp m with h|h
    · simp only [A,mem_insert,mem_singleton] at h
      exact h.elim (fun eq => (bz.ne eq.symm).elim) (fun e => e.elim
        (fun eq => eq.symm ▸ ja) (fun eq => eq.symm ▸ jc))
    · exact Classical.byContradiction fun n => (mem_sdiff.mp h).2
        (mem_union.mpr (.inl (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_N.mpr bz,n⟩))))
  have out {z : V} (h : z ∈ U) (d : z ∈ D) : z ∈ A :=
    (mem_union.mp h).resolve_right fun r => (mem_sdiff.mp r).2 d
  have cut {i : V} {P : Finset V} (m : i ∈ J) (w : wing G b i P ⊆ D) :
      ∀ z ∈ U, z ∈ wing G b i P → z = i := by
    intro z h r
    have u := out h (w r)
    rcases mem_insert.mp r with e|f
    · exact e
    obtain ⟨ne,n⟩ := mem_erase.mp (mem_sdiff.mp f).1
    have az := mem_N.mp (mem_sdiff.mp n).1
    have zj : z ∈ J := by
      simp only [A,mem_insert,mem_singleton] at u
      rcases u.resolve_left ne with rfl|rfl
      · exact ja
      · exact jc
    exact (ij m zj az).elim
  have legal : Legal G A R := by
    constructor
    · have ad : A ⊆ D := by
        simp only [A,insert_subset_iff,singleton_subset_iff,D,B,wing,mem_union,mem_insert]
        tauto
      exact disjoint_left.mpr fun _ h r => (mem_sdiff.mp r).2 (ad h)
    intro i h
    simp only [A,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact ⟨fun z hz q => t.core.not_lone (mem_N.mp
        (j (keep (mem_neighbors.mpr ⟨hz,q.1⟩)))) q,ij.subset keep⟩
    · exact wing_legal t ba k ik ja ij keep (cut ja (fun _ q =>
        mem_union.mpr (.inr (mem_union.mpr (.inl q)))))
    · exact wing_legal t bc l il jc ij keep (cut jc (fun _ q =>
        mem_union.mpr (.inr (mem_union.mpr (.inr q)))))
  have left (w) (m : w ∈ R) (g : G.Adj a w) : F.Adj a w := by
    have p := wing_neighbors (K := K) ja ij keep (cut (P := K) ja (fun _ q =>
      mem_union.mpr (.inr (mem_union.mpr (.inl q)))))
      (mem_neighbors.mpr ⟨mem_union_right _ m,g⟩)
    have ne : w ≠ b := fun e => disjoint_left.mp legal.1 (mem_insert_self _ _) (e ▸ m)
    exact mem_N.mp (mem_sdiff.mp (mem_erase.mp (k ((mem_insert.mp p).resolve_left ne))).2).1
  have right (w) (m : w ∈ R) (g : G.Adj c w) : F.Adj c w := by
    have p := wing_neighbors (K := L) jc ij keep (cut (P := L) jc (fun _ q =>
      mem_union.mpr (.inr (mem_union.mpr (.inr q)))))
      (mem_neighbors.mpr ⟨mem_union_right _ m,g⟩)
    have ne : w ≠ b := fun e => disjoint_left.mp legal.1 (mem_insert_self _ _) (e ▸ m)
    exact mem_N.mp (mem_sdiff.mp (mem_erase.mp (l ((mem_insert.mp p).resolve_left ne))).2).1
  have saved : ∃ z ∈ R, F.Adj b z := by
    have rest : ¬ J ⊆ {a,c} := fun s => by
      have := card_le_card s
      rw [card_pair_eq_two_iff.mpr ac] at this
      omega
    obtain ⟨z,mem,outside⟩ := not_subset.mp rest
    have bz := mem_N.mp (j mem)
    have avoid {i : V} {P : Finset V} (u : i ∈ J) (ne : z ≠ i) :
        z ∉ wing G b i P := by
      intro h
      have t := (mem_erase.mp (mem_sdiff.mp ((mem_insert.mp h).resolve_left ne)).1).2
      exact ij u mem (mem_N.mp (mem_sdiff.mp t).1)
    refine ⟨z,mem_sdiff.mpr ⟨mem_univ _,?_⟩,bz⟩
    simp only [mem_insert,mem_singleton] at outside
    intro h
    rcases mem_union.mp h with hb|r
    · exact (mem_sdiff.mp ((mem_insert.mp hb).resolve_left bz.ne.symm)).2 mem
    exact (mem_union.mp r).elim (avoid ja (fun e => outside (.inl e)))
      (avoid jc (fun e => outside (.inr e)))
  have small : 23 ≤ D.card := by
    by_contra! bad
    obtain ⟨z,m,bz⟩ := saved
    apply t.no (.star b a c z R ba bc ac legal m bz left right ?_)
    unfold R
    rw [card_sdiff_of_subset (subset_univ D),card_univ]
    omega
  have ca := wing_cost t ba k kn
  have cc := wing_cost t bc l ln
  have cb : B.card + J.card ≤ 13 := by
    have u := card_insert_le b (N G b \ J)
    have h := card_le_card adj
    have v : (N G b).card ≤ 12 := t.bd b
    unfold B
    have u' : (insert b (N G b \ J)).card ≤ (N G b).card - J.card + 1 := by
      simpa only [card_sdiff_of_subset adj] using u
    omega
  have d : D.card ≤ B.card + (wing G b a K ∪ wing G b c L).card := card_union_le _ _
  have s := card_union_add_card_inter (wing G b a K) (wing G b c L)
  omega

theorem Tight.score (t : Tight G F) {J : Finset V}
    (j : J ⊆ N F b) (ij : Independent G J) (ja : a ∈ J) (jc : c ∈ J) (ac : a ≠ c) :
    J.card + codegree G b a + codegree G b c ≤ 10 := by
  obtain ⟨K,k,kn,ik⟩ := pool_pair t.core t.hk (fun _ _ _ => mem_univ _) (mem_N.mp (j ja)).symm
  obtain ⟨L,l,ln,il⟩ := pool_pair t.core t.hk (fun _ _ _ => mem_univ _) (mem_N.mp (j jc)).symm
  by_cases large : 3 ≤ J.card
  · have := t.star j ij ja jc ac k ik kn l il ln large
    omega
  have := t.cap (mem_N.mp (j ja))
  have := t.cap (mem_N.mp (j jc))
  omega

end Erdos151
