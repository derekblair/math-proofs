import MathProofs.Erdos151.RamseyTight83

/-! A vertex of degree six whose deletion leaves 83 edges has
at most one two-step walk ending at another vertex of degree six.
Six such vertices cannot occur among seven of degree six. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type} [Fintype V] {A : SimpleGraph V} {S T : Finset V} {u v w y z : V}

/-- Both the other endpoint and the intermediate vertex are unique. -/
theorem Thin.unique_walk83 (h : Thin A S 8) (n : S.card = 34)
    (i : u ∈ S) (j : v ∈ S) (k : w ∈ S)
    (a : (neighborsIn A S u).card = 6) (b : (neighborsIn A S v).card = 6)
    (c : (neighborsIn A S w).card = 6) (m : mass A (dual A S u) = 166)
    (uv : u ≠ v) (uw : u ≠ w) (l : y ∈ label A S u v) (r : z ∈ label A S u w) :
    v = w ∧ y = z := by
  have size : (dual A S u).card = 27 := by
    have := dual_size (G := A) i
    omega
  obtain ⟨low,one⟩ := (h.away i).rare83 size m
  have loss {x t : V} (p : x ∈ S) (d : (neighborsIn A S x).card = 6)
      (ne : u ≠ x) (hit : t ∈ label A S u x) :
      x ∈ ((dual A S u).filter fun x => (neighborsIn A (dual A S u) x).card = 5) ∧
        (label A S u x).card ≤ 1 := by
    obtain ⟨q,e,f⟩ := mem_label.mp hit
    have out : x ∈ dual A S u :=
      mem_dual.mpr ⟨p,ne.symm,h.tf q i p e.symm f.symm⟩
    have := low x out
    have := degree_split out
    have := card_pos.mpr (show (label A S u x).Nonempty from ⟨t,hit⟩)
    exact ⟨mem_filter.mpr ⟨out,by omega⟩,by omega⟩
  obtain ⟨left,cap⟩ := loss j b uv l
  have eq := card_le_one_iff.mp one left (loss k c uw r).1
  subst w
  exact ⟨rfl,card_le_one_iff.mp cap l r⟩

theorem Thin.no_triple_tight83 (h : Thin A S 8) (n : S.card = 34)
    (i : u ∈ S) (j : v ∈ S) (k : w ∈ S) (d : y ∈ S)
    (a : (neighborsIn A S u).card = 6) (b : (neighborsIn A S v).card = 6)
    (c : (neighborsIn A S w).card = 6) (m : mass A (dual A S u) = 166)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (hu : A.Adj u y) (hv : A.Adj v y) (hw : A.Adj w y) : False :=
  vw (h.unique_walk83 (y := y) (z := y) n i j k a b c m uv uw
    (mem_label.mpr ⟨d,hu,hv⟩) (mem_label.mpr ⟨d,hu,hw⟩)).1

/-- Keep all neighbors at the exceptional vertex and only exclusive
neighbors elsewhere. These disjoint sets would occupy at least 35 places. -/
theorem Thin.no_seven_tight83 (h : Thin A S 8) (n : S.card = 34)
    (sub : T ⊆ S) (size : T.card = 7) (six : ∀ x ∈ T, (neighborsIn A S x).card = 6)
    (tight : ∀ x ∈ T, x ≠ z → mass A (dual A S x) = 166) : False := by
  let shared := fun x => (neighborsIn A S x).filter fun t =>
    x ≠ z ∧ ∃ v ∈ T, x ≠ v ∧ A.Adj v t
  let keep := fun x => neighborsIn A S x \ shared x
  have small (x) (i : x ∈ T) : (shared x).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro t r l q
    obtain ⟨a,ne,v,j,xv,vt⟩ := mem_filter.mp l
    obtain ⟨b,_,w,k,xw,wr⟩ := mem_filter.mp q
    obtain ⟨st,xt⟩ := mem_neighbors.mp a
    obtain ⟨sr,xr⟩ := mem_neighbors.mp b
    exact (h.unique_walk83 (y := t) (z := r) n (sub i) (sub j) (sub k) (six x i) (six v j) (six w k)
      (tight x i ne) xv xw (mem_label.mpr ⟨st,xt,vt⟩) (mem_label.mpr ⟨sr,xr,wr⟩)).2
  have big (x) (i : x ∈ T) : 5 ≤ (keep x).card := by
    have := small x i
    unfold keep
    rw [card_sdiff_of_subset (show shared x ⊆ neighborsIn A S x from filter_subset _ _),six x i]
    omega
  have sep : (T : Set V).PairwiseDisjoint keep := by
    intro x i v j ne
    apply disjoint_left.mpr
    intro t l r
    obtain ⟨a,b⟩ := mem_sdiff.mp l
    obtain ⟨c,d⟩ := mem_sdiff.mp r
    by_cases eq : x = z
    · have vz : v ≠ z := fun e => ne (eq.trans e.symm)
      exact d (mem_filter.mpr ⟨c,vz,x,i,ne.symm,(mem_neighbors.mp a).2⟩)
    exact b (mem_filter.mpr ⟨a,eq,v,j,ne,(mem_neighbors.mp c).2⟩)
  have inside : T.biUnion keep ⊆ S := by
    intro t l
    obtain ⟨x,_,a⟩ := mem_biUnion.mp l
    exact (mem_neighbors.mp (mem_sdiff.mp a).1).1
  have upper := card_le_card inside
  rw [card_biUnion sep,n] at upper
  have lower := sum_le_sum big
  rw [sum_const,smul_eq_mul,size] at lower
  omega

end Erdos151
