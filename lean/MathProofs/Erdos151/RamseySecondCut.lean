import MathProofs.Erdos151.RamseyRegular119

/-! At the new lower endpoint all 34 first deletions are tight.
In every resulting 26-vertex graph at least fourteen vertices
give equality in one of two consecutive deletion bounds. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}

def TightCut (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
  ((dual G S x).card = 19 ∧ mass G (dual G S x) = 72) ∨
  ((dual G S x).card = 20 ∧ mass G (dual G S x) = 86)

def Sharp26 (G : SimpleGraph V) (S : Finset V) : Prop :=
  S.card = 26 ∧ mass G S = 140 ∧
    (∀ x ∈ S, 3 ≤ (neighborsIn G S x).card) ∧ 14 ≤ (S.filter fun x => TightCut G S x).card

theorem Thin.tight_line (h : Thin G S 7) (n : S.card = 26) (x) (m : x ∈ S) :
    8 * (neighborsIn G S x).card + 98 + (if (neighborsIn G S x).card ≤ 2 then 26 else 0) ≤
      mass G (dual G S x) + 2 * ((neighborsIn G S x).card * (neighborsIn G S x).card) +
        if TightCut G S x then 2 else 0 := by
  have r := h.away m
  obtain ⟨sz,b⟩ := edge_bounds 6 (by decide) r
  change (dual G S x).card < 24 at sz
  have t := dual_size (G := G) m
  have up := h.deg m
  have low : 2 ≤ (neighborsIn G S x).card := by omega
  have f := r.fortythree_edges
  obtain ⟨_,even⟩ := mass_even G (dual G S x)
  rw [show (dual G S x).card = 26 - ((neighborsIn G S x).card + 1) by omega] at b
  unfold TightCut
  generalize (neighborsIn G S x).card = d at *
  interval_cases d <;> norm_num
  · change 132 ≤ _ at b
    omega
  · change 114 ≤ _ at b
    omega
  · change 98 ≤ _ at b
    omega
  · have := f (by omega)
    split <;> omega
  · change 72 ≤ _ at b
    split <;> omega
  · change 60 ≤ _ at b
    omega

theorem Thin.sharp26 (h : Thin G S 7) (n : S.card = 26) (m : mass G S = 140) :
    Sharp26 G S := by
  have t := sum_le_sum (h.tight_line n)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ← mul_sum,← mul_sum,← rowsum_total,← sum_filter,← sum_filter,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,n,← mass,m] at t
  have q := sum_congr (s₁ := S) rfl (fun _ u => h.mass_split u)
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,n,m] at q
  have := card_filter_le S (fun x => TightCut G S x)
  refine ⟨n,m,?_,by omega⟩
  intro x u
  by_contra! small
  have := card_pos.mpr (show (S.filter fun v => (neighborsIn G S v).card ≤ 2).Nonempty from
    ⟨x,mem_filter.mpr ⟨u,by omega⟩⟩)
  omega

theorem Thin.second119 (h : Thin G S 8) (n : S.card = 34) (m : mass G S = 238)
    (v) (u : v ∈ S) : Sharp26 G (dual G S v) := by
  have reg := h.regular119 n m
  have d := reg v u
  have t := dual_size (G := G) u
  have p := h.mass_split u
  rw [rowsum,sum_congr rfl (fun _ i => reg _ (mem_neighbors.mp i).1),sum_const,smul_eq_mul,d] at p
  exact (h.away u).sharp26 (by omega) (by omega)

theorem Thin.eliminate119 (h : Thin G S 8) (n : S.card = 34)
    (nineteen : ∀ T ⊆ S, Thin G T 6 → T.card = 19 → 74 ≤ mass G T)
    (twenty : ∀ T ⊆ S, Thin G T 6 → T.card = 20 → 88 ≤ mass G T) :
    240 ≤ mass G S := by
  have := h.no118 n
  obtain ⟨_,ev⟩ := mass_even G S
  by_contra! low
  obtain ⟨x,u⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨_,_,_,many⟩ := h.second119 n (by omega) x u
  obtain ⟨y,m⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 14) many)
  obtain ⟨v,c⟩ := mem_filter.mp m
  have r := (h.away u).away v
  have sub : dual G (dual G S x) y ⊆ S := sdiff_subset.trans sdiff_subset
  rcases c with ⟨sz,q⟩ | ⟨sz,q⟩
  · have := nineteen _ sub r sz
    omega
  · have := twenty _ sub r sz
    omega

end Erdos151
