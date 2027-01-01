import MathProofs.Erdos151.RamseyPocket113

/-! Price the contacts between the sixteen private vertices and the six
pair vertices. In the short test retain the 80-edge case only when the
pair vertices extend to an independent seven outside the centers. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Pocket115
open ActiveCuts.RowMasks Contact109 Frozen PocketPrices110

variable {V : Type} {G : SimpleGraph V} {S C P D : Finset V}

def count (G : SimpleGraph V) (D P : Finset V) (k : ℕ) :=
  D.filter fun x => (neighborsIn G P x).card = k

/-- A pair vertex has at most four private neighbors. Adjoin its two
centers and the vertex of the complementary pair to those neighbors. -/
theorem four [DecidableEq V] (h : Cut G S C P) (p) (i : p ∈ P) :
    (neighborsIn G ((S \ C) \ P) p).card ≤ 4 := by
  let L := neighborsIn G C p
  let N := neighborsIn G ((S \ C) \ P) p
  have own : L ∈ C.powersetCard 2 := by
    rw [← h.pairs]
    exact mem_image_of_mem _ i
  obtain ⟨sub,two⟩ := mem_powersetCard.mp own
  have other : C \ L ∈ C.powersetCard 2 := mem_powersetCard.mpr ⟨sdiff_subset,by
    rw [card_sdiff_of_subset sub,h.four,two]⟩
  rw [← h.pairs] at other
  obtain ⟨q,j,eq⟩ := mem_image.mp other
  have inside : N ⊆ (S \ C) \ P := filter_subset _ _
  have sep : Disjoint N L := disjoint_left.mpr fun _ m n =>
    (mem_sdiff.mp (mem_sdiff.mp (inside m)).1).2 (sub n)
  have ns : N ∪ L ⊆ S := union_subset (inside.trans (sdiff_subset.trans sdiff_subset))
    (sub.trans h.centers)
  have pi := (mem_sdiff.mp (h.outside i)).1
  have qi := mem_sdiff.mp (h.outside j)
  have free : Independent G (N ∪ L) := (neighbors_independent h.thin.tf pi).subset
    (union_subset (filter_subset_filter _ (sdiff_subset.trans sdiff_subset))
      (filter_subset_filter _ h.centers))
  have extra : Independent G (insert q (N ∪ L)) := by
    apply free.insert_with
    intro x m e
    rcases mem_union.mp m with k|k
    · obtain ⟨a,r⟩ := card_eq_one.mp (h.single x (inside k))
      have am : a ∈ neighborsIn G C x := by rw [r]; exact mem_singleton_self _
      obtain ⟨ac,ax⟩ := mem_neighbors.mp am
      have no : a ∉ L := fun l => h.thin.tf pi (ns (mem_union_left _ k)) (h.centers ac)
        (mem_neighbors.mp k).2 (mem_neighbors.mp l).2 ax
      have aq : a ∈ neighborsIn G C q := by rw [eq]; exact mem_sdiff.mpr ⟨ac,no⟩
      exact h.thin.tf qi.1 (ns (mem_union_left _ k)) (h.centers ac) e (mem_neighbors.mp aq).2 ax
    have hit : x ∈ neighborsIn G C q := mem_neighbors.mpr ⟨sub k,e⟩
    rw [eq] at hit
    exact (mem_sdiff.mp hit).2 k
  have out : q ∉ N ∪ L := fun m => (mem_union.mp m).elim
    (fun t => (mem_sdiff.mp (inside t)).2 j) (fun t => qi.2 (sub t))
  have bound := h.thin.cap _ (insert_subset qi.1 ns) extra
  rw [card_insert_of_notMem out,card_union_of_disjoint sep,two] at bound
  change N.card ≤ 4
  omega

/-- At most two private vertices have the same unique pair contact.
Indeed they are independent, and we may adjoin all five remaining pairs. -/
theorem twoOwners [DecidableEq V] (h : Thin G (D ∪ P) 7) (sep : Disjoint D P)
    (free : Independent G P) (six : P.card = 6) (p) (i : p ∈ P) :
    (neighborsIn G (count G D P 1) p).card ≤ 2 := by
  let T := neighborsIn G (count G D P 1) p
  have sub : T ⊆ D := (filter_subset _ _).trans (filter_subset _ _)
  have ind : Independent G T := (neighbors_independent h.tf (mem_union_right _ i)).subset
    (filter_subset_filter _ ((show count G D P 1 ⊆ D from filter_subset _ _).trans subset_union_left))
  have cross (x) (m : x ∈ T) (y) (j : y ∈ P.erase p) (e : G.Adj x y) : False := by
    obtain ⟨k,r⟩ := mem_neighbors.mp m
    have one : (neighborsIn G P x).card = 1 := (mem_filter.mp k).2
    exact (mem_erase.mp j).1 (card_le_one_iff.mp one.le
      (mem_neighbors.mpr ⟨(mem_erase.mp j).2,e⟩) (mem_neighbors.mpr ⟨i,r.symm⟩))
  have cap := h.cap (T ∪ P.erase p) (union_subset_union sub (erase_subset _ _)) (by
    intro x y a b e
    rcases mem_union.mp a with a|a <;> rcases mem_union.mp b with b|b
    · exact ind a b e
    · exact cross x a y b e
    · exact cross y b x a e.symm
    exact free (mem_erase.mp a).2 (mem_erase.mp b).2 e)
  rw [card_union_of_disjoint ((sep.mono_left sub).mono_right (erase_subset _ _)),
    card_erase_of_mem i,six] at cap
  change T.card ≤ 2
  omega

def Balance (G : SimpleGraph V) (D P : Finset V) : Prop :=
  let total := links G P D + 2*(count G D P 0).card
  20 ≤ total ∧ (total = 20 →
    (count G D P 1).card = 12 ∧
    (∀ p ∈ P, (neighborsIn G (count G D P 1) p).card = 2) ∧
    (∀ x ∈ D, (neighborsIn G P x).card ≤ 2))

theorem balance [DecidableEq V] (h : Thin G (D ∪ P) 7) (sep : Disjoint D P)
    (free : Independent G P) (six : P.card = 6) (size : D.card = 16) :
    Balance G D P := by
  let T := count G D P 1
  have line (x) (_ : x ∈ D) : 2 ≤ (neighborsIn G P x).card +
      2*(if (neighborsIn G P x).card = 0 then 1 else 0) +
      (if (neighborsIn G P x).card = 1 then 1 else 0) := by
    split_ifs <;> omega
  have low := sum_le_sum line
  rw [sum_const,smul_eq_mul,size,sum_add_distrib,sum_add_distrib,← mul_sum,
    ← card_filter,← card_filter,incidence_flip G D P] at low
  change 16*2 ≤ links G P D + 2*(count G D P 0).card + T.card at low
  have eq : (∑ p ∈ P, (neighborsIn G T p).card) = T.card := by
    have one (x) (m : x ∈ T) : (neighborsIn G P x).card = 1 := (mem_filter.mp m).2
    rw [incidence_flip,sum_congr rfl one,sum_const,smul_eq_mul,mul_one]
  have bound := twoOwners h sep free six
  have high := sum_le_sum bound
  rw [eq,sum_const,smul_eq_mul,six] at high
  unfold Balance
  dsimp only
  refine ⟨by omega,fun tight => ⟨by change T.card = 12; omega,?_,?_⟩⟩
  · intro p i
    by_contra ne
    have strict := sum_lt_sum bound ⟨p,i,lt_of_le_of_ne (bound p i) ne⟩
    rw [eq,sum_const,smul_eq_mul,six] at strict
    omega
  intro x i
  by_contra! big
  have strict := sum_lt_sum line ⟨x,i,by split_ifs <;> omega⟩
  rw [sum_const,smul_eq_mul,size,sum_add_distrib,sum_add_distrib,← mul_sum,
    ← card_filter,← card_filter,incidence_flip G D P] at strict
  change 16*2 < links G P D + 2*(count G D P 0).card + T.card at strict
  omega

/-- All of these restrictions refer only to the induced cut. -/
def Restrictions [DecidableEq V] (G : SimpleGraph V) (S C P : Finset V) : Prop :=
  let D := (S \ C) \ P
  152 + mass G P ≤ mass G S ∧
    (∀ p ∈ P, (neighborsIn G D p).card ≤ 4) ∧
    (Independent G P → 18 ≤ links G P D ∧ Balance G D P) ∧
    (mass G S ≤ 158 ∨ (mass G S = 160 ∧ Independent G P ∧ (count G D P 0).Nonempty))

def Cover : Prop :=
  ∀ {V : Type} {G : SimpleGraph V} {S C P : Finset V}, Cut G S C P →
    mass G S ≤ 160 → Restrictions G S C P →
    ∃ t ∈ Pocket113.entries, ∃ f, Layout G S t.1 f

variable {A : SimpleGraph (Fin 34)} {B : Finset (Fin 34)} {z : Fin 34}

set_option maxHeartbeats 800000 in
theorem floor (p : PairShape A B z) (sevens : OutsideSevens A B z)
    (free : Independent A (pairVertices A B z)) :
    let D := PocketSum.privatePart A B z
    let P := pairVertices A B z
    18 ≤ links A P D ∧ Balance A D P := by
  let S := others A B z
  let P := pairVertices A B z
  let D := S \ P
  have sub : P ⊆ S := filter_subset _ _
  have thin : Thin A S 7 := (p.thin.away (mem_univ z)).restrict sdiff_subset
  have h := of_pair p
  have size : S.card = 22 := by
    change (dual A univ z \ B.erase z).card = 22
    rw [card_sdiff_of_subset h.centers,h.size,h.four]
  have six : P.card = 6 := p.count
  have n : D.card = 16 := by rw [show D = S \ P from rfl,card_sdiff_of_subset sub,size,six]
  have all : D ∪ P = S := sdiff_union_of_subset sub
  have bal : Balance A D P := balance (by rw [all]; exact thin) sdiff_disjoint free six n
  refine ⟨?_,bal⟩
  change 18 ≤ links A P D
  by_cases b : (count A D P 0).Nonempty
  · obtain ⟨x,i⟩ := b
    obtain ⟨dx,no⟩ := mem_filter.mp i
    obtain ⟨sx,out⟩ := mem_sdiff.mp dx
    let I := insert x P
    let R := S \ I
    have inside : I ⊆ S := insert_subset sx sub
    have ind : Independent A I := free.insert_with fun y j e =>
      (not_nonempty_iff_eq_empty.mpr (card_eq_zero.mp no)) ⟨y,mem_neighbors.mpr ⟨j,e⟩⟩
    have seven : I.card = 7 := by rw [show I = insert x P from rfl,card_insert_of_notMem out,six]
    have ri : R ⊆ D := sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _)
    have dis : Disjoint R I := sdiff_disjoint
    have parts : R ∪ I = S := sdiff_union_of_subset inside
    have lower := (show Thin A (R ∪ I) 7 by rw [parts]; exact thin).into_maximum seven ind dis
    change 2 * R.card ≤ links A R I + 7 at lower
    have nr : R.card = 15 := by rw [show R = S \ I from rfl,card_sdiff_of_subset inside,size,seven]
    have pay : links A R I ≤ (neighborsIn A R x).card + links A P D := by
      have small := links_mono (G := A) (U := P) ri
      rw [links_flip A R P,links_flip A D P] at small
      rw [links_flip,show I = insert x P from rfl,links,sum_insert out]
      exact Nat.add_le_add_left small _
    have deg : (neighborsIn A R x).card ≤ 6 := by
      obtain ⟨a,eq⟩ := card_eq_one.mp (PocketSum.one_center (show x ∈ PocketSum.privatePart A B z from dx))
      have hit : a ∈ neighborsIn A (B.erase z) x := by rw [eq]; exact mem_singleton_self _
      obtain ⟨member,edge⟩ := mem_neighbors.mp hit
      have miss : a ∉ neighborsIn A R x :=
        fun j => (mem_sdiff.mp (mem_sdiff.mp (ri (mem_neighbors.mp j).1)).1).2 member
      have inc : insert a (neighborsIn A R x) ⊆ neighborsIn A (dual A univ z) x :=
        insert_subset (mem_neighbors.mpr ⟨h.centers member,edge⟩)
          (filter_subset_filter _ (sdiff_subset.trans sdiff_subset))
      have bound := (card_le_card inc).trans (h.thin.deg (mem_sdiff.mp sx).1)
      rw [card_insert_of_notMem miss] at bound
      omega
    rcases sevens I inside ind seven with high|low
    · change 24 ≤ links A R I at high
      omega
    have := low x (mem_insert_self x P)
    change (neighborsIn A R x).card ≤ 5 at this
    omega
  have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp b)
  have := bal.1
  omega

private theorem transport {d e : DecidableEq V} (cut : @Cut V d G S C P) :
    @Cut V e G S C P := by
  cases Subsingleton.elim d e
  exact cut

private theorem transfer {d e : DecidableEq V} (u : @Restrictions V d G S C P) :
    @Restrictions V e G S C P := by
  cases Subsingleton.elim d e
  exact u

set_option maxHeartbeats 800000 in
theorem contact (c : Cover) (cost : Pocket113.Prices) : PocketContactTest 258 := by
  intro G B z p _ budget _ sevens _ window
  have cut := of_pair p
  have cap : mass G (dual G univ z) ≤ 160 := by
    rcases window with lo|⟨eq,_⟩ <;> omega
  obtain ⟨t,k,f,r⟩ := c (transport cut) cap (by
    apply transfer (d := inferInstance)
    refine ⟨budget.lower,four cut,floor p sevens,?_⟩
    rcases window with lo|⟨eq,I,s,ind,n,pairs,_⟩
    · exact .inl lo
    have one : (I \ pairVertices G B z).card = 1 := by
      rw [card_sdiff_of_subset pairs,n,p.count]
    obtain ⟨x,i⟩ := card_pos.mp (show 0 < (I \ pairVertices G B z).card by omega)
    obtain ⟨m,out⟩ := mem_sdiff.mp i
    refine .inr ⟨eq,ind.subset pairs,x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨s m,out⟩,?_⟩⟩
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    exact fun _ j => ind m (pairs (mem_neighbors.mp j).1) (mem_neighbors.mp j).2)
  have bound := List.all_eq_true.mp Pocket113.gaps t k
  obtain ⟨inside,each⟩ := cost t k
  have ok : spokeCheck 7 7 t.1 = true := by
    apply spoke (ps := t.2.2) (b := t.2.1)
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨bound,List.all_eq_true.mpr fun a i => decide_eq_true (inside a i)⟩,
      List.all_eq_true.mpr fun x i => decide_eq_true (each x i)⟩
  exact (not_lt_of_ge p.cut.1.ge) (r.spoke_bound p.thin (mem_univ z) ok)

end Erdos151.Pocket115
