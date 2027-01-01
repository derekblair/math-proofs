import MathProofs.Erdos151.RamseyRareSevenPath
import MathProofs.Erdos151.RamseyRare83

/-! At the missed triple there is only one possible walk to
another triple. The two leaves require different destinations.
For a missed double the walks between the leaves instead have
distinct intermediate vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks.RareSeven
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point}

theorem no_double (q : CutDouble A L x) (floor : 40 ≤ ∑ w, (L w).card) : False := by
  obtain ⟨a,c,size⟩ := double_path q floor
  have p := q.data
  obtain ⟨y,j,z,k,ne,ay,az,l,r⟩ := c.cut_leaves p.rows size
  obtain ⟨d,pay,yd,zd,hit⟩ := q.shared c.mem j k ne ay az l r
  have ad : a ≠ d := by
    intro eq
    rw [← eq,p.no_spare q.two.ge q.miss c.mem] at pay
    omega
  have finish (u v : Point) (i : u ∈ triples L) (t : v ∈ triples L)
      (uv : u ≠ v) (au : A.Adj a u) (av : A.Adj a v) (ud : A.Adj u d) (vd : A.Adj v d)
      (one : (neighborsIn A (triples L) u).card = 1)
      (paid : (∑ w ∈ neighborsIn A univ u, spare A L w) = 2) : False := by
    have cut := cut_account p.rows u
    rw [p.edge,q.six i,one,paid] at cut
    exact ad (p.rows.thin.unique_walk83 (y := a) (z := d) (by simp)
      (mem_univ u) (mem_univ v) (mem_univ v) (q.six i) (q.six t) (q.six t) (by omega) uv uv
      (mem_label.mpr ⟨mem_univ _,au.symm,av.symm⟩) (mem_label.mpr ⟨mem_univ _,ud,vd⟩)).2
  exact hit.elim (finish y z j k ne ay az yd zd l) (finish z y k j ne.symm az ay zd yd r)

/-- Even if all the spare were concentrated at a single common
neighbor, its degree is at least five, so it could not pay four. -/
private theorem shared_spare (p : Seven127 A L) (i : x ∈ triples L)
    (miss : ¬ (neighborsIn A (triples L) x).Nonempty) (j : y ∈ triples L)
    (yx : y ≠ x) (low : (neighborsIn A (triples L) y).card ≤ 1) :
    (neighborsIn A (triples L) y).card = 1 ∧ (label A univ x y).Nonempty := by
  have big : 2 ≤ (L x).card := by have := mem_triple.mp i; omega
  have cut : mass A (dual A univ x) = 166 := by
    rcases p.miss_cut big miss with h|h
    · have := mem_triple.mp i
      have := h.1
      omega
    exact h.2.2
  have need := spare_row p.rows p.edge y
  rw [mem_triple.mp j] at need
  obtain ⟨d,k,paid⟩ : ∃ d ∈ neighborsIn A univ y, 0 < spare A L d := by
    by_contra! no
    rw [sum_eq_zero fun w m => Nat.eq_zero_of_le_zero (no w m)] at need
    omega
  have common (w) (m : w ∈ neighborsIn A univ y) (pay : 0 < spare A L w) :
      w ∈ label A univ x y := by
    have e := (mem_neighbors.mp m).2
    have ne : w ≠ x := fun eq => miss ⟨y,mem_neighbors.mpr ⟨j,eq ▸ e.symm⟩⟩
    exact mem_label.mpr ⟨mem_univ _,(p.exhaust big miss).2 w ne pay,e⟩
  have first := common d k paid
  have six {v} (m : v ∈ triples L) := CutMissTriple.six p big miss m
  have zero (w) (m : w ∈ (neighborsIn A univ y).erase d) : spare A L w = 0 := by
    by_contra nz
    obtain ⟨ne,u⟩ := mem_erase.mp m
    exact ne (p.rows.thin.unique_walk83 (by simp) (mem_univ x) (mem_univ y) (mem_univ y)
      (six i) (six j) (six j) cut yx.symm yx.symm (common w u (Nat.pos_of_ne_zero nz)) first).2
  rw [← add_sum_erase _ _ k,sum_eq_zero zero,add_zero] at need
  have cap : spare A L d ≤ 3 := by
    have := min_five p.rows.thin d
    unfold spare
    omega
  exact ⟨by omega,d,first⟩

set_option maxHeartbeats 800000 in
theorem no_triple (p : Seven127 A L) (floor : 40 ≤ ∑ w, (L w).card)
    (i : x ∈ triples L) (miss : ¬ (neighborsIn A (triples L) x).Nonempty) : False := by
  have big : 2 ≤ (L x).card := by have := mem_triple.mp i; omega
  have cut : mass A (dual A univ x) = 166 := by
    rcases p.miss_cut big miss with h|h
    · have := mem_triple.mp i
      have := h.1
      omega
    exact h.2.2
  have six {v} (m : v ∈ triples L) := CutMissTriple.six p big miss m
  have unique (u) (j : u ∈ triples L) (v) (k : v ∈ triples L)
      (l : (neighborsIn A (triples L) u).card = 1)
      (r : (neighborsIn A (triples L) v).card = 1) : u = v := by
    have diff (w) (one : (neighborsIn A (triples L) w).card = 1) : w ≠ x := by
      intro eq
      rw [eq] at one
      exact miss (card_pos.mp (by omega))
    obtain ⟨_,d⟩ := (shared_spare p i miss j (diff u l) l.le).2
    obtain ⟨_,f⟩ := (shared_spare p i miss k (diff v r) r.le).2
    exact (p.rows.thin.unique_walk83 (by simp) (mem_univ x) (mem_univ u) (mem_univ v)
      (six i) (six j) (six k) cut (diff u l).symm (diff v r).symm d f).1
  have no : NoPair A L := fun u j v k e l r => e.ne (unique u j v k l r)
  have hit (u) (j : u ∈ triples L) (ux : u ≠ x) : (neighborsIn A (triples L) u).Nonempty := by
    apply card_pos.mp
    by_contra! low
    have := (shared_spare p i miss j ux (by omega)).1
    omega
  obtain ⟨a,c,size⟩ := path (x := x) p floor no hit
    (fun _ two _ => exists_mem_ne (p.second i miss two).2 x)
  obtain ⟨u,j,v,k,ne,_,_,l,r⟩ := c.cut_leaves p.rows size
  exact ne (unique u j v k l r)

end Erdos151.MarkSums.TripleBlocks.RareSeven
