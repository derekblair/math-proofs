import MathProofs.Erdos151.RamseyFortyThreeEdges

/-! The improved bounds on 26 and 27 vertices force equality at
every vertex of a 119-edge residual. In particular a short row is
impossible at this order. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}

theorem Thin.seventyeight_edges (h : Thin G S 7) (n : S.card = 27) : 156 ≤ mass G S := by
  have b := (edge_bounds 7 (by decide) h).2
  rw [n] at b
  change 154 ≤ mass G S at b
  obtain ⟨_,eq⟩ := mass_even G S
  by_contra! low
  have t : Descent G S [(14,20,42)] :=
    h.descent n (show mass G S = 2 * 77 by omega) 10 98 (by decide)
      (by decide) (by decide +kernel) (fun _ _ _ _ => trivial)
  obtain ⟨T,s,d,k⟩ := t
  obtain ⟨z,m⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨size,count,_⟩ := k z m
  have := (h.away (s m)).fortythree_edges size
  omega

theorem Thin.regular119 (h : Thin G S 8) (n : S.card = 34) (m : mass G S = 238) :
    Uniform G S 7 := by
  have each (x) (u : x ∈ S) :
      11 * (neighborsIn G S x).card + 161 + (if (neighborsIn G S x).card = 7 then 0 else 1) ≤
      mass G (dual G S x) + 2 * ((neighborsIn G S x).card * (neighborsIn G S x).card) := by
    have r := h.away u
    obtain ⟨size,bound⟩ := edge_bounds 7 (by decide) r
    change (dual G S x).card < 30 at size
    have eq := dual_size (G := G) u
    have a := r.seventy_edges
    have b := r.seventyeight_edges
    have low : 4 ≤ (neighborsIn G S x).card := by omega
    have up := h.deg u
    rw [show (dual G S x).card = 34 - ((neighborsIn G S x).card + 1) by omega] at bound
    generalize (neighborsIn G S x).card = d at *
    interval_cases d <;> norm_num
    · change 194 ≤ _ at bound
      omega
    · change 172 ≤ _ at bound
      omega
    · have := b (by omega)
      omega
    · have := a (by omega)
      omega
    · change 122 ≤ _ at bound
      omega
  intro v p
  by_contra ne
  have point (x) (u : x ∈ S) : 11 * (neighborsIn G S x).card + 161 ≤
      mass G (dual G S x) + 2 * ((neighborsIn G S x).card * (neighborsIn G S x).card) :=
    (Nat.le_add_right _ _).trans (each x u)
  have lt := each v p
  rw [ite_eq_right ne] at lt
  have strict := sum_lt_sum point ⟨v,p,lt⟩
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,
    ← mul_sum,← rowsum_total,n,← mass,m] at strict
  have eq := sum_congr (s₁ := S) rfl (fun _ u => h.mass_split u)
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,n,m] at eq
  omega

variable {X : Fin 34 → Finset (Fin 34)} {lo hi : ℕ}

theorem ResidualGraph.thin34 (r : ResidualGraph lo hi X) : Thin r.graph univ 8 := by
  constructor
  · intro x y z _ _ _ xy xz yz
    exact disjoint_left.mp (r.edge x y xy).2 xz yz
  · intro I _ ind
    exact r.cap I (fun _ m => disjoint_left.mpr fun _ n e => ind m n e)

theorem ResidualGraph.at119 (r : ResidualGraph lo hi X) :
    ResidualGraph 119 hi X ∧ ((∑ i, (X i).card) = 238 → ∀ x, (X x).card = 7) := by
  have size : (univ : Finset (Fin 34)).card = 34 := by simp
  have t := r.thin34.no118 size
  rw [r.mass_eq] at t
  refine ⟨⟨r.loopless,r.edge,t,r.upper,r.cap⟩,?_⟩
  intro m x
  have deg := r.thin34.regular119 size (r.mass_eq.trans m) x (mem_univ x)
  have eq : neighborsIn r.graph univ x = X x := by
    ext y
    rw [mem_neighbors]
    exact ⟨And.right,fun e => ⟨mem_univ _,e⟩⟩
  rwa [eq] at deg

theorem ResidualGraph.short120 (r : ResidualGraph lo hi X)
    {B : Finset (Fin 34)} (five : B.card = 5) (high : 38 ≤ ∑ z ∈ B, (X z).card) :
    ResidualGraph 120 hi X := by
  obtain ⟨r',reg⟩ := r.at119
  refine ⟨r.loopless,r.edge,?_,r.upper,r.cap⟩
  have lb := r'.lower
  obtain ⟨_,even⟩ := mass_even r.graph univ
  rw [r.mass_eq] at even
  by_contra! low
  have point (x) (_ : x ∈ B) := reg (by omega) x
  rw [sum_congr rfl point,sum_const,smul_eq_mul,five] at high
  omega

end Erdos151
