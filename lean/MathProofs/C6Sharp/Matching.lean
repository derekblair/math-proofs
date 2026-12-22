import MathProofs.C6Sharp.Scaffolds

/-! Opposite endpoints, augmentation and a first bound from a maximum matching. -/

open Finset

namespace C6OppositePairStocks

open Finset
open scoped BigOperators

/-- Both sides of a matching pair cannot have distinct outside neighbors.
If both sides are used, every spoke on them ends at the same single outside
vertex. The two-spoke option is available only when an admissible column
can contain both sides. -/
theorem pair_stock {U : Type*} [Fintype U]
    (L R : U → Prop) [DecidablePred L] [DecidablePred R]
    (l r cross : Nat) (hc : ∀ u, L u → R u → 2 ≤ cross)
    (lb : (univ.filter L).card ≤ l) (rb : (univ.filter R).card ≤ r)
    (opposite : ∀ x y, L x → R y → x = y) :
    (univ.filter L).card + (univ.filter R).card ≤ max l (max r cross) := by
  classical
  by_cases le : (univ.filter L).Nonempty
  · by_cases re : (univ.filter R).Nonempty
    · obtain ⟨x,hx⟩ := le
      obtain ⟨y,hy⟩ := re
      have lx := (mem_filter.mp hx).2
      have ry := (mem_filter.mp hy).2
      have eq := opposite x y lx ry
      subst y
      have a : (univ.filter L).card ≤ 1 := card_le_one.mpr (fun p hp q hq =>
        (opposite p x (mem_filter.mp hp).2 ry).trans
          (opposite q x (mem_filter.mp hq).2 ry).symm)
      have b : (univ.filter R).card ≤ 1 := card_le_one.mpr (fun p hp q hq =>
        (opposite x p lx (mem_filter.mp hp).2).symm.trans
          (opposite x q lx (mem_filter.mp hq).2))
      have h := hc x lx ry
      exact (show (univ.filter L).card + (univ.filter R).card ≤ cross by omega).trans
        ((le_max_right r cross).trans (le_max_right l (max r cross)))
    · have z : univ.filter R = ∅ := not_nonempty_iff_eq_empty.mp re
      simpa only [z,card_empty,Nat.add_zero] using lb.trans (le_max_left l (max r cross))
  · have z : univ.filter L = ∅ := not_nonempty_iff_eq_empty.mp le
    simpa only [z,card_empty,Nat.zero_add] using rb.trans
      ((le_max_left r cross).trans (le_max_right l (max r cross)))

theorem pair_total {I U : Type*} [Fintype I] [Fintype U]
    (T : I × Bool → U → Prop) [DecidableRel T]
    (room : I × Bool → Nat) (cross : I → Nat)
    (column : ∀ i u, T (i,false) u → T (i,true) u → 2 ≤ cross i)
    (row : ∀ p, (univ.filter (T p)).card ≤ room p)
    (opp : ∀ i x y, T (i,false) x → T (i,true) y → x = y) :
    (∑ p, (univ.filter (T p)).card) ≤
      ∑ i, max (room (i,false)) (max (room (i,true)) (cross i)) := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  rw [Fintype.sum_bool]
  simpa only [Nat.add_comm] using pair_stock (T (i,false)) (T (i,true))
    (room (i,false)) (room (i,true)) (cross i) (column i)
    (row (i,false)) (row (i,true)) (opp i)

end C6OppositePairStocks
namespace C6OrientedCount
open Finset

/-- Count primary-incidence edges, secondary-secondary edges, and the at
most one outside edge at each secondary. No disjointness of the three images
is needed for the upper bound. -/
theorem edge_count {V : Type*} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (k Δ : ℕ) (p q : Fin k → V) (sub : H ≤ G)
    (cap : ∀ i, G.degree (p i) ≤ Δ)
    (cover : ∀ ⦃x y⦄, H.Adj x y →
      (∃ i, x = p i) ∨ (∃ i, x = q i) ∨ (∃ i, y = p i) ∨ (∃ i, y = q i))
    (sparse : ∀ i x y,
      (¬ ∃ j, x = p j ∨ x = q j) → (¬ ∃ j, y = p j ∨ y = q j) →
      H.Adj (q i) x → H.Adj (q i) y → x = y) :
    H.edgeFinset.card ≤ k * Δ + k.choose 2 + k := by
  classical
  let N (i : Fin k) := G.neighborFinset (p i)
  let A : Finset (Sym2 V) := ((univ : Finset (Fin k)).sigma N).image fun e => s(p e.1,e.2)
  let B : Finset (Sym2 V) := ((⊤ : SimpleGraph (Fin k)).edgeFinset).image (Sym2.map q)
  let O (i : Fin k) :=
    (H.neighborFinset (q i)).filter fun x => ¬ ∃ j, x = p j ∨ x = q j
  let C : Finset (Sym2 V) := ((univ : Finset (Fin k)).sigma O).image fun e => s(q e.1,e.2)
  have aSize : A.card ≤ k * Δ := by
    apply Finset.card_image_le.trans
    rw [card_sigma]
    calc
      _ ≤ ∑ _ : Fin k, Δ := Finset.sum_le_sum fun i _ => cap i
      _ = _ := by simp
  have bSize : B.card ≤ k.choose 2 := by
    apply Finset.card_image_le.trans
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have oSize (i : Fin k) : (O i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,ox⟩ := mem_filter.mp hx
    obtain ⟨hy,oy⟩ := mem_filter.mp hy
    exact sparse i x y ox oy ((H.mem_neighborFinset _ _).mp hx)
      ((H.mem_neighborFinset _ _).mp hy)
  have cSize : C.card ≤ k := by
    apply Finset.card_image_le.trans
    rw [card_sigma]
    calc
      _ ≤ ∑ _ : Fin k, (1 : ℕ) := Finset.sum_le_sum fun i _ => oSize i
      _ = _ := by simp
  have primary (i : Fin k) (y : V) (h : H.Adj (p i) y) : s(p i,y) ∈ A :=
    mem_image.mpr ⟨⟨i,y⟩, mem_sigma.mpr ⟨mem_univ _, (G.mem_neighborFinset _ _).mpr (sub h)⟩, rfl⟩
  have internal (i j : Fin k) (h : H.Adj (q i) (q j)) : s(q i,q j) ∈ B := by
    have ne : i ≠ j := fun he => h.ne (congrArg q he)
    exact mem_image.mpr ⟨s(i,j), SimpleGraph.mem_edgeFinset.mpr
      ((⊤ : SimpleGraph (Fin k)).mem_edgeSet.mpr ne), rfl⟩
  have external (i : Fin k) (y : V) (out : ¬ ∃ j, y = p j ∨ y = q j)
      (h : H.Adj (q i) y) : s(q i,y) ∈ C :=
    mem_image.mpr ⟨⟨i,y⟩, mem_sigma.mpr ⟨mem_univ _,
      mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr h, out⟩⟩, rfl⟩
  have classifySecondary (i : Fin k) (y : V) (h : H.Adj (q i) y) :
      s(q i,y) ∈ (A ∪ B) ∪ C := by
    by_cases out : ∃ j, y = p j ∨ y = q j
    · obtain ⟨j, rfl | rfl⟩ := out
      · rw [Sym2.eq_swap]
        exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (primary j _ h.symm))))
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (internal i j h))))
    · exact mem_union.mpr (Or.inr (external i y out h))
  have subset : H.edgeFinset ⊆ (A ∪ B) ∪ C := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have h := H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      rcases cover h with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (primary i y h))))
      · exact classifySecondary i y h
      · rw [Sym2.eq_swap]
        exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (primary i x h.symm))))
      · rw [Sym2.eq_swap]
        exact classifySecondary i x h.symm
  have hs := Finset.card_le_card subset
  have hu := Finset.card_union_le (A ∪ B) C
  have hv := Finset.card_union_le A B
  omega

/-- Orient a matched pair towards a secondary with at most one neighbor
outside the matching support. The only use of maximality is supplied as
`opposite`; the matching cover (no edge with both endpoints unmatched) is
supplied separately. -/
theorem edge_count_from_opposite {V : Type*} [Fintype V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (k Δ : ℕ) (e : Fin k → Bool → V) (sub : H ≤ G)
    (cap : ∀ v, G.degree v ≤ Δ)
    (cover : ∀ ⦃x y⦄, H.Adj x y →
      (∃ i b, x = e i b) ∨ (∃ i b, y = e i b))
    (opposite : ∀ i x y,
      (¬ ∃ j b, x = e j b) → (¬ ∃ j b, y = e j b) →
      H.Adj (e i false) x → H.Adj (e i true) y → x = y) :
    H.edgeFinset.card ≤ k * Δ + k.choose 2 + k := by
  classical
  let Out (x : V) := ¬ ∃ j b, x = e j b
  let HB (i : Fin k) : Prop := ∃ y, Out y ∧ H.Adj (e i true) y
  let p (i : Fin k) := if HB i then e i true else e i false
  let q (i : Fin k) := if HB i then e i false else e i true
  have all (i : Fin k) (b : Bool) : e i b = p i ∨ e i b = q i := by
    by_cases h : HB i <;> cases b <;> simp [p,q,h]
  have outside (x : V) (hx : ¬ ∃ j, x = p j ∨ x = q j) : Out x := by
    rintro ⟨j,b,rfl⟩
    exact hx ⟨j,all j b⟩
  refine edge_count G H k Δ p q sub (fun i => cap (p i)) ?_ ?_
  · intro x y h
    rcases cover h with ⟨i,b,rfl⟩ | ⟨i,b,rfl⟩ <;> rcases all i b with hb | hb
    · exact Or.inl ⟨i,hb⟩
    · exact Or.inr (Or.inl ⟨i,hb⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i,hb⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i,hb⟩))
  · intro i x y hx hy hax hay
    by_cases h : HB i
    · obtain ⟨z,hz,haz⟩ := show HB i from h
      have hxz := opposite i x z (outside x hx) hz (by simpa [q,h] using hax) haz
      have hyz := opposite i y z (outside y hy) hz (by simpa [q,h] using hay) haz
      exact hxz.trans hyz.symm
    · have hx' : H.Adj (e i true) x := by simpa [q,h] using hax
      exact (h ⟨x, outside x hx, hx'⟩).elim

end C6OrientedCount

namespace C6MaxMatching
open Finset

variable {V : Type*} [DecidableEq V]

def Apart (e f : V × V) : Prop :=
  e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

omit [DecidableEq V] in
theorem Apart.symm {e f : V × V} (h : Apart e f) : Apart f e :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

def IsMatching (R : V → V → Prop) (M : Finset (V × V)) : Prop :=
  (∀ e ∈ M, e.1 ≠ e.2 ∧ R e.1 e.2) ∧
  (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Apart e f)

def Unmatched (M : Finset (V × V)) (z : V) : Prop :=
  ∀ e ∈ M, z ≠ e.1 ∧ z ≠ e.2

/-- Replace (xy) by (xu,yv) if the two new endpoints are different
and previously unmatched. Consequently in a maximum matching such two
unmatched neighbors must be the same. -/
theorem unmatched_neighbors_eq {R : V → V → Prop} {M : Finset (V × V)}
    (hM : IsMatching R M)
    (maximal : ∀ N, IsMatching R N → N.card ≤ M.card)
    {x y u v : V} (hxy : (x,y) ∈ M)
    (hu : Unmatched M u) (hv : Unmatched M v)
    (hxu : R x u) (hyv : R y v) : u = v := by
  by_contra hne
  let B := M.erase (x,y)
  let N := insert (x,u) (insert (y,v) B)
  have base {e : V × V} (he : e ∈ B) : e ∈ M := mem_of_mem_erase he
  have nx : (x,u) ∉ B := by
    intro hh
    exact (hu (x,u) (base hh)).2 rfl
  have ny : (y,v) ∉ B := by
    intro hh
    exact (hv (y,v) (base hh)).2 rfl
  have xy : x ≠ y := (hM.1 (x,y) hxy).1
  have nxy : (x,u) ≠ (y,v) := fun e => xy (congrArg Prod.fst e)
  have X : ∀ e ∈ B, Apart (x,u) e := by
    intro e he
    have h := hM.2 (x,y) hxy e (base he) (ne_of_mem_erase he).symm
    exact ⟨h.1,h.2.1,(hu e (base he)).1,(hu e (base he)).2⟩
  have Y : ∀ e ∈ B, Apart (y,v) e := by
    intro e he
    have h := hM.2 (x,y) hxy e (base he) (ne_of_mem_erase he).symm
    exact ⟨h.2.2.1,h.2.2.2,(hv e (base he)).1,(hv e (base he)).2⟩
  have cross : Apart (x,u) (y,v) :=
    ⟨xy,(hv (x,y) hxy).1.symm,(hu (x,y) hxy).2,hne⟩
  have hm : IsMatching R N := by
    constructor
    · intro e he
      simp only [N, mem_insert] at he
      rcases he with rfl | rfl | he
      · exact ⟨(hu (x,y) hxy).1.symm,hxu⟩
      · exact ⟨(hv (x,y) hxy).2.symm,hyv⟩
      · exact hM.1 e (base he)
    · intro e he f hf hne
      simp only [N, mem_insert] at he hf
      rcases he with rfl | rfl | he <;> rcases hf with rfl | rfl | hf
      · exact (hne rfl).elim
      · exact cross
      · exact X f hf
      · exact cross.symm
      · exact (hne rfl).elim
      · exact Y f hf
      · exact (X e he).symm
      · exact (Y e he).symm
      · exact hM.2 e (base he) f (base hf) hne
  have hnot : (x,u) ∉ insert (y,v) B := by simp [nxy,nx]
  have hc : N.card = M.card + 1 := by
    change (insert (x,u) (insert (y,v) B)).card = M.card + 1
    rw [card_insert_of_notMem hnot, card_insert_of_notMem ny]
    have hB : B.card = M.card - 1 := card_erase_of_mem hxy
    have hp := card_pos.mpr ⟨(x,y),hxy⟩
    omega
  have hb := maximal N hm
  omega

/-- At least one endpoint of a matched edge has at most one unmatched neighbor. -/
theorem one_endpoint_sparse {R : V → V → Prop} {M : Finset (V × V)}
    (hM : IsMatching R M)
    (maximal : ∀ N, IsMatching R N → N.card ≤ M.card)
    {x y : V} (hxy : (x,y) ∈ M) :
    (∀ u v, Unmatched M u → Unmatched M v → R x u → R x v → u = v) ∨
    (∀ u v, Unmatched M u → Unmatched M v → R y u → R y v → u = v) := by
  classical
  by_cases h : ∃ w, Unmatched M w ∧ R y w
  · obtain ⟨w, hw, hy⟩ := h
    left
    intro u v hu hv hxu hxv
    exact (unmatched_neighbors_eq hM maximal hxy hu hw hxu hy).trans
      (unmatched_neighbors_eq hM maximal hxy hv hw hxv hy).symm
  · right
    intro u v hu _ hy _
    exact (h ⟨u,hu,hy⟩).elim

theorem unmatched_independent {R : V → V → Prop} {M : Finset (V × V)}
    (hM : IsMatching R M)
    (maximal : ∀ N, IsMatching R N → N.card ≤ M.card)
    {u v : V} (hu : Unmatched M u) (hv : Unmatched M v) (hn : u ≠ v) :
    ¬ R u v := by
  intro huv
  have hnew : (u,v) ∉ M := fun hm => (hu (u,v) hm).1 rfl
  have hsep : ∀ e ∈ M, Apart (u,v) e := by
    intro e he
    exact ⟨(hu e he).1, (hu e he).2, (hv e he).1, (hv e he).2⟩
  have hm : IsMatching R (insert (u,v) M) := by
    constructor
    · intro e he
      rcases mem_insert.mp he with rfl | he
      · exact ⟨hn, huv⟩
      · exact hM.1 e he
    · intro e he f hf hne
      rcases mem_insert.mp he with rfl | he <;> rcases mem_insert.mp hf with rfl | hf
      · exact (hne rfl).elim
      · exact hsep f hf
      · exact (hsep e he).symm
      · exact hM.2 e he f hf hne
  have hh := maximal (insert (u,v) M) hm
  rw [card_insert_of_notMem hnew] at hh
  omega

theorem small_matching_bound_arithmetic {k Δ edges : ℕ} (hk : k ≤ 3) (hd : 7 ≤ Δ)
    (bound : edges ≤ k * Δ + k.choose 2 + k) :
    edges ≤ 7 * Δ - 21 := by
  interval_cases k <;> norm_num at bound ⊢ <;> omega

end C6MaxMatching

namespace C6MaxMatching
open Finset

/-- A labelled collection of pairwise-disjoint graph edges, viewed as a
finite set of ordered edge representatives. -/
def reps {V : Type} [DecidableEq V] {k : ℕ} (e : Fin k → Bool → V) :
    Finset (V × V) := (univ : Finset (Fin k)).image fun i => (e i false, e i true)

theorem reps_matching {V : Type} [DecidableEq V] {k : ℕ}
    {H : SimpleGraph V} {e : Fin k → Bool → V}
    (inject : Function.Injective (fun p : Fin k × Bool => e p.1 p.2))
    (edges : ∀ i, H.Adj (e i false) (e i true)) :
    IsMatching H.Adj (reps e) := by
  constructor
  · intro f hf
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    exact ⟨(edges i).ne, edges i⟩
  · intro f hf g hg hfg
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    obtain ⟨j,_,rfl⟩ := mem_image.mp hg
    have hne : i ≠ j := fun h => hfg (congrArg (fun t => (e t false,e t true)) h)
    have diff (a b : Bool) : e i a ≠ e j b :=
      fun h => hne (congrArg Prod.fst (@inject (i,a) (j,b) h))
    exact ⟨diff false false,diff false true,diff true false,diff true true⟩

theorem reps_card {V : Type} [DecidableEq V] {k : ℕ}
    {e : Fin k → Bool → V}
    (inject : Function.Injective (fun p : Fin k × Bool => e p.1 p.2)) :
    (reps e).card = k := by
  have f : Function.Injective (fun i : Fin k => (e i false,e i true)) :=
    fun i j h => congrArg Prod.fst
      (@inject (i,false) (j,false) (congrArg Prod.fst h))
  unfold reps
  rw [card_image_of_injective _ f, card_univ, Fintype.card_fin]

theorem reps_unmatched_iff {V : Type} [DecidableEq V] {k : ℕ}
    (e : Fin k → Bool → V) (v : V) :
    Unmatched (reps e) v ↔ ¬ ∃ i b, v = e i b := by
  constructor
  · intro h
    rintro ⟨i,b,rfl⟩
    have hi : (e i false,e i true) ∈ reps e := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    cases b
    · exact (h _ hi).1 rfl
    · exact (h _ hi).2 rfl
  · intro h f hf
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    exact ⟨fun hv => h ⟨i,false,hv⟩, fun hv => h ⟨i,true,hv⟩⟩

/-- Bound an actual graph using a largest family of disjoint edge
representatives. Maximality here is by cardinality, not by inclusion. -/
theorem edge_count_of_maximum {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (k Δ : ℕ) (e : Fin k → Bool → V) (sub : H ≤ G)
    (cap : ∀ x, G.degree x ≤ Δ)
    (inj : Function.Injective (fun p : Fin k × Bool => e p.1 p.2))
    (edges : ∀ i, H.Adj (e i false) (e i true))
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ k) :
    H.edgeFinset.card ≤ k * Δ + k.choose 2 + k := by
  classical
  have hm := reps_matching inj edges
  have hmax : ∀ N, IsMatching H.Adj N → N.card ≤ (reps e).card := by
    intro N h
    rw [reps_card inj]
    exact maximum N h
  apply C6OrientedCount.edge_count_from_opposite G H k Δ e sub cap
  · intro x y hxy
    by_contra! h
    exact unmatched_independent hm hmax ((reps_unmatched_iff e x).mpr (fun ⟨i,b,hh⟩ => h.1 i b hh))
      ((reps_unmatched_iff e y).mpr (fun ⟨i,b,hh⟩ => h.2 i b hh)) hxy.ne hxy
  · intro i x y hx hy hix hiy
    have hi : (e i false,e i true) ∈ reps e := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    exact unmatched_neighbors_eq hm hmax hi
      ((reps_unmatched_iff e x).mpr hx) ((reps_unmatched_iff e y).mpr hy) hix hiy

theorem small_maximum_edge_bound {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (k Δ : ℕ) (e : Fin k → Bool → V) (sub : H ≤ G)
    (cap : ∀ x, G.degree x ≤ Δ)
    (inj : Function.Injective (fun p : Fin k × Bool => e p.1 p.2))
    (edges : ∀ i, H.Adj (e i false) (e i true))
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ k)
    (hk : k ≤ 3) (hd : 7 ≤ Δ) :
    H.edgeFinset.card ≤ 7*Δ - 21 :=
  small_matching_bound_arithmetic hk hd (edge_count_of_maximum G H k Δ e sub cap inj edges maximum)

/-- Every finite actual graph has an injectively indexed largest family
of disjoint edges. The objective counts unordered edges once because
two orientations of the same edge cannot occur together. -/
theorem exists_maximum_indexed {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) :
    ∃ k : ℕ, ∃ e : Fin k → Bool → V,
      Function.Injective (fun p : Fin k × Bool => e p.1 p.2) ∧
      (∀ i, H.Adj (e i false) (e i true)) ∧
      (∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ k) := by
  classical
  let F := (univ : Finset (Finset (V × V))).filter (IsMatching H.Adj)
  have empty : F.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [IsMatching]⟩⟩
  obtain ⟨M,hMF,hMax⟩ := exists_max_image F Finset.card empty
  have hM := (mem_filter.mp hMF).2
  let lab := M.equivFin.symm
  let e (i : Fin M.card) (b : Bool) := if b then (lab i).val.2 else (lab i).val.1
  refine ⟨M.card,e,?_,?_,?_⟩
  · intro p q h
    obtain ⟨i,a⟩ := p
    obtain ⟨j,b⟩ := q
    change e i a = e j b at h
    by_cases hij : i = j
    · subst j
      have ne := (hM.1 _ (lab i).property).1
      cases a <;> cases b <;> simp_all [e]
    · have hd : (lab i).val ≠ (lab j).val := fun hh => hij (lab.injective (Subtype.ext hh))
      have hs := hM.2 _ (lab i).property _ (lab j).property hd
      cases a <;> cases b <;> simp [e] at h
      · exact (hs.1 h).elim
      · exact (hs.2.1 h).elim
      · exact (hs.2.2.1 h).elim
      · exact (hs.2.2.2 h).elim
  · intro i
    exact (hM.1 _ (lab i).property).2
  · intro N hN
    exact hMax N (mem_filter.mpr ⟨mem_univ _,hN⟩)

/-- End-to-end for the finite graph branch in which all matchings have
at most three edges, using the precise ordered-representative predicate. -/
theorem small_matching_cap_edge_bound {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (Δ : ℕ) (hd : 7 ≤ Δ) (sub : H ≤ G) (cap : ∀ x, G.degree x ≤ Δ)
    (matchCap : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3) :
    H.edgeFinset.card ≤ 7*Δ - 21 := by
  obtain ⟨k,e,hi,he,hm⟩ := exists_maximum_indexed H
  have hk : k ≤ 3 := by
    have h := matchCap (reps e) (reps_matching hi he)
    simpa only [reps_card hi] using h
  exact small_maximum_edge_bound G H k Δ e sub cap hi he hm hk hd

end C6MaxMatching
