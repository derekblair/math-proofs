import Mathlib
namespace C8OrientedCount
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

#print axioms edge_count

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

#print axioms edge_count_from_opposite

end C8OrientedCount


namespace C8MaxMatching
open Finset

variable {V : Type*} [DecidableEq V]

def Apart (e f : V × V) : Prop :=
  e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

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

#print axioms unmatched_neighbors_eq
#print axioms one_endpoint_sparse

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

#print axioms unmatched_independent
#print axioms small_matching_bound_arithmetic
end C8MaxMatching

namespace C8MaxMatching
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
  apply C8OrientedCount.edge_count_from_opposite G H k Δ e sub cap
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

#print axioms edge_count_of_maximum
#print axioms small_maximum_edge_bound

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

#print axioms exists_maximum_indexed
#print axioms small_matching_cap_edge_bound

end C8MaxMatching

namespace C8OrientedCount
open Finset
theorem edge_count_budget {V : Type*} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (k Δ Bnd : ℕ) (p q : Fin k → V) (sub : H ≤ G)
    (cap : ∀ i, G.degree (p i) ≤ Δ)
    (cover : ∀ ⦃x y⦄, H.Adj x y →
      (∃ i, x = p i) ∨ (∃ i, x = q i) ∨ (∃ i, y = p i) ∨ (∃ i, y = q i))
    (budget : (∑ i : Fin k, ((H.neighborFinset (q i)).filter
      fun x => ¬ ∃ j, x = p j ∨ x = q j).card) ≤ Bnd) :
    H.edgeFinset.card ≤ k * Δ + k.choose 2 + Bnd := by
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
  have cSize : C.card ≤ Bnd := by
    apply Finset.card_image_le.trans
    rw [card_sigma]
    exact budget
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


/-- If every endpoint has at most one neighbor outside the matching support,
count all support-support edges and all exterior edges. -/
theorem support_sparse_count {V I : Type*} [Fintype V] [Fintype I]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (p : I → V)
    (cover : ∀ ⦃x y⦄, H.Adj x y → (∃ i, x = p i) ∨ (∃ i, y = p i))
    (sparse : ∀ i x y, (¬ ∃ j, x = p j) → (¬ ∃ j, y = p j) →
      H.Adj (p i) x → H.Adj (p i) y → x = y) :
    H.edgeFinset.card ≤ (Fintype.card I).choose 2 + Fintype.card I := by
  classical
  let B : Finset (Sym2 V) := (⊤ : SimpleGraph I).edgeFinset.image (Sym2.map p)
  let O (i : I) := (H.neighborFinset (p i)).filter fun x => ¬ ∃ j, x = p j
  let C : Finset (Sym2 V) := ((univ : Finset I).sigma O).image fun e => s(p e.1,e.2)
  have bSize : B.card ≤ (Fintype.card I).choose 2 :=
    Finset.card_image_le.trans_eq SimpleGraph.card_edgeFinset_top_eq_card_choose_two
  have oSize (i : I) : (O i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,ox⟩ := mem_filter.mp hx
    obtain ⟨hy,oy⟩ := mem_filter.mp hy
    exact sparse i x y ox oy ((H.mem_neighborFinset _ _).mp hx)
      ((H.mem_neighborFinset _ _).mp hy)
  have cSize : C.card ≤ Fintype.card I := by
    apply Finset.card_image_le.trans
    rw [card_sigma]
    calc
      _ ≤ ∑ _ : I, (1 : ℕ) := Finset.sum_le_sum fun i _ => oSize i
      _ = _ := by simp
  have classify (i : I) (y : V) (h : H.Adj (p i) y) : s(p i,y) ∈ B ∪ C := by
    by_cases b : ∃ j, y = p j
    · obtain ⟨j,rfl⟩ := b
      have ne : i ≠ j := fun he => h.ne (congrArg p he)
      exact mem_union.mpr (Or.inl (mem_image.mpr ⟨s(i,j), SimpleGraph.mem_edgeFinset.mpr
        ((⊤ : SimpleGraph I).mem_edgeSet.mpr ne), rfl⟩))
    · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨⟨i,y⟩,mem_sigma.mpr ⟨mem_univ _,
        mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr h, b⟩⟩,rfl⟩))
  have subset : H.edgeFinset ⊆ B ∪ C := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have h := H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      rcases cover h with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact classify i y h
      · rw [Sym2.eq_swap]
        exact classify i x h.symm
  have hs := Finset.card_le_card subset
  have hu := Finset.card_union_le B C
  omega

/-- Degree-six sharpening, routed by whether any endpoint has no exterior
neighbor. If every endpoint has an exterior neighbor, opposite-end
uniqueness makes each endpoint exterior-sparse. -/
theorem degree_six_from_opposite {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (k : ℕ) (e : Fin k → Bool → V) (sub : H ≤ G)
    (cap : ∀ v, G.degree v ≤ 6) (small : k ≤ 3)
    (cover : ∀ ⦃x y⦄, H.Adj x y →
      (∃ i b, x = e i b) ∨ (∃ i b, y = e i b))
    (opposite : ∀ i x y,
      (¬ ∃ j b, x = e j b) → (¬ ∃ j b, y = e j b) →
      H.Adj (e i false) x → H.Adj (e i true) y → x = y) :
    H.edgeFinset.card ≤ 23 := by
  classical
  let Out (x : V) := ¬ ∃ j b, x = e j b
  let Has (i : Fin k) (b : Bool) : Prop := ∃ y, Out y ∧ H.Adj (e i b) y
  by_cases all : ∀ i b, Has i b
  · let e' (a : Fin k × Bool) := e a.1 a.2
    have hb := support_sparse_count H e' (by
      intro x y h
      rcases cover h with ⟨i,b,he⟩ | ⟨i,b,he⟩
      · exact Or.inl ⟨(i,b),he⟩
      · exact Or.inr ⟨(i,b),he⟩) (by
      intro a x y hx hy hax hay
      have ox : Out x := fun ⟨i,b,h⟩ => hx ⟨(i,b),h⟩
      have oy : Out y := fun ⟨i,b,h⟩ => hy ⟨(i,b),h⟩
      obtain ⟨i,b⟩ := a
      cases b
      · obtain ⟨z,oz,haz⟩ := all i true
        exact (opposite i x z ox oz hax haz).trans (opposite i y z oy oz hay haz).symm
      · obtain ⟨z,oz,haz⟩ := all i false
        exact (opposite i z x oz ox haz hax).symm.trans (opposite i z y oz oy haz hay))
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hb
    have arith (n : ℕ) (hn : n ≤ 3) : (n * 2).choose 2 + n * 2 ≤ 23 := by
      interval_cases n <;> decide
    exact hb.trans (arith k small)
  · push Not at all
    obtain ⟨i,b,hb⟩ := all
    let p (j : Fin k) := if Has j true then e j true else e j false
    let q (j : Fin k) := if Has j true then e j false else e j true
    have same (j : Fin k) (t : Bool) : e j t = p j ∨ e j t = q j := by
      by_cases h : Has j true <;> cases t <;> simp [p,q,h]
    have outside (x : V) (hx : ¬ ∃ j, x = p j ∨ x = q j) : Out x := by
      rintro ⟨j,b,rfl⟩
      exact hx ⟨j,same j b⟩
    let O (j : Fin k) := (H.neighborFinset (q j)).filter fun x => ¬ ∃ j, x = p j ∨ x = q j
    have sparse (j : Fin k) : (O j).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨ax,ox⟩ := mem_filter.mp hx
      obtain ⟨ay,oy⟩ := mem_filter.mp hy
      have hax := (H.mem_neighborFinset _ _).mp ax
      have hay := (H.mem_neighborFinset _ _).mp ay
      by_cases h : Has j true
      · obtain ⟨z,hz,haz⟩ := show Has j true from h
        have hxz := opposite j x z (outside x ox) hz (by simpa [q,h] using hax) haz
        have hyz := opposite j y z (outside y oy) hz (by simpa [q,h] using hay) haz
        exact hxz.trans hyz.symm
      · have hx' : H.Adj (e j true) x := by simpa [q,h] using hax
        exact (h ⟨x, outside x ox, hx'⟩).elim
    have empty : O i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨ha,ho⟩ := mem_filter.mp hx
      have hadj := (H.mem_neighborFinset _ _).mp ha
      by_cases h : Has i true
      · cases b
        · exact hb ⟨x, outside x ho, by simpa [q,h] using hadj⟩
        · exact hb h
      · exact h ⟨x, outside x ho, by simpa [q,h] using hadj⟩
    have sumCap : (∑ j : Fin k, (O j).card) ≤ k - 1 := by
      rw [← Finset.sum_erase_add _ _ (mem_univ i)]
      simp only [empty,card_empty,add_zero]
      calc
        _ ≤ ∑ j ∈ (univ : Finset (Fin k)).erase i, (1 : ℕ) :=
          Finset.sum_le_sum fun j _ => sparse j
        _ = _ := by simp
    have hh := edge_count_budget G H k 6 (k-1) p q sub (fun j => cap (p j))
      (by
        intro x y h
        rcases cover h with ⟨j,b,rfl⟩ | ⟨j,b,rfl⟩ <;> rcases same j b with he | he
        · exact Or.inl ⟨j,he⟩
        · exact Or.inr (Or.inl ⟨j,he⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨j,he⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨j,he⟩))) sumCap
    have arith (n : ℕ) (hn : n ≤ 3) : n * 6 + n.choose 2 + (n - 1) ≤ 23 := by
      interval_cases n <;> decide
    exact hh.trans (arith k small)

#print axioms edge_count_budget
#print axioms support_sparse_count
#print axioms degree_six_from_opposite
end C8OrientedCount


namespace C8MaxMatching
open Finset

theorem degree_six_of_maximum {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (k : ℕ) (e : Fin k → Bool → V) (sub : H ≤ G)
    (cap : ∀ x, G.degree x ≤ 6)
    (inj : Function.Injective (fun p : Fin k × Bool => e p.1 p.2))
    (edges : ∀ i, H.Adj (e i false) (e i true))
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ k)
    (small : k ≤ 3) : H.edgeFinset.card ≤ 23 := by
  classical
  have hm := reps_matching inj edges
  have hmax : ∀ N, IsMatching H.Adj N → N.card ≤ (reps e).card := by
    intro N h
    rw [reps_card inj]
    exact maximum N h
  apply C8OrientedCount.degree_six_from_opposite G H k e sub cap small
  · intro x y hxy
    by_contra! h
    exact unmatched_independent hm hmax ((reps_unmatched_iff e x).mpr (fun ⟨i,b,hh⟩ => h.1 i b hh))
      ((reps_unmatched_iff e y).mpr (fun ⟨i,b,hh⟩ => h.2 i b hh)) hxy.ne hxy
  · intro i x y hx hy hix hiy
    have hi : (e i false,e i true) ∈ reps e := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    exact unmatched_neighbors_eq hm hmax hi
      ((reps_unmatched_iff e x).mpr hx) ((reps_unmatched_iff e y).mpr hy) hix hiy

theorem degree_six_small_matching_bound {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (sub : H ≤ G) (cap : ∀ x, G.degree x ≤ 6)
    (matchCap : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3) :
    H.edgeFinset.card ≤ 23 := by
  obtain ⟨k,e,hi,he,hm⟩ := exists_maximum_indexed H
  have hk : k ≤ 3 := by
    have h := matchCap (reps e) (reps_matching hi he)
    simpa only [reps_card hi] using h
  exact degree_six_of_maximum G H k e sub cap hi he hm hk

#print axioms degree_six_of_maximum
#print axioms degree_six_small_matching_bound
end C8MaxMatching
