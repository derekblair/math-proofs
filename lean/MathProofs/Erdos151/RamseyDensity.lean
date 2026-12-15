import MathProofs.Erdos151.RamseyPriority

/-! Sparse residuals alone suffice at orders 43 and 44. No extension
test or label assignment is needed for these intermediate bounds. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {q a b : ℕ}

def NoSparse (q a b : ℕ) : Prop :=
  ∀ X : Fin q → Finset (Fin q), ¬ ResidualGraph a b X

theorem Census34.dense (h : Census34) (k : ℕ) (small : k < 129) :
    NoSparse 34 117 k := by
  intro X r
  have full : ResidualGraph 117 130 X :=
    ⟨r.loopless,r.edge,r.lower,by have := r.upper; omega,r.cap⟩
  obtain ⟨Y,s,m⟩ := exists_minimal_le_of_wellFoundedLT (ResidualGraph 117 130) X full
  obtain ⟨p,t⟩ := h Y m
  have sub : arcs (bitGraph 34 base34) ⊆ arcs (reindexed X p) := by
    rintro ⟨i,j⟩ e
    exact mem_arcs.mpr (decide_eq_true (s (p i) (t i j (mem_arcs.mp e))))
  have c := card_le_card sub
  rw [facts34.1,count_arcs] at c
  have := r.upper
  omega

theorem NoSparse.bound (ban : NoSparse q a b) (h : Thin G S 8)
    (n : S.card = q) (lb : 2 * a ≤ mass G S) : 2 * (b + 1) ≤ mass G S := by
  by_contra! low
  obtain ⟨_,even⟩ := mass_even G S
  obtain ⟨f,fi,fe⟩ := numbering n
  let X := fun i => univ.filter fun j => G.Adj (f i) (f j)
  have fs (i) : f i ∈ S := fe ▸ mem_image_of_mem f (mem_univ i)
  have cx (i) : (X i).card = (neighborsIn G S (f i)).card := by
    have e : (X i).image f = neighborsIn G S (f i) := by
      unfold neighborsIn
      rw [← fe,filter_image]
    exact (card_image_of_injective _ fi).symm.trans (congrArg card e)
  have total : ∑ i, (X i).card = mass G S := by
    rw [sum_congr rfl (fun i _ => cx i)]
    exact (sum_image (f := fun z => (neighborsIn G S z).card)
      (s := univ) fi.injOn).symm.trans (by rw [fe]; rfl)
  refine ban X ⟨fun _ t => (mem_filter.mp t).2.ne rfl,?_,by omega,by omega,?_⟩
  · intro i j e
    have adj := (mem_filter.mp e).2
    refine ⟨mem_filter.mpr ⟨mem_univ _,adj.symm⟩,disjoint_left.mpr ?_⟩
    intro z u w
    exact h.tf (fs i) (fs j) (fs z) adj (mem_filter.mp u).2 (mem_filter.mp w).2
  · intro I ind
    have cap := h.cap (I.image f) (image_subset_iff.mpr (fun i _ => fs i)) (by
      intro x y u w e
      obtain ⟨i,s,rfl⟩ := mem_image.mp u
      obtain ⟨j,t,rfl⟩ := mem_image.mp w
      exact disjoint_left.mp (ind i s) t (mem_filter.mpr ⟨mem_univ _,e⟩))
    rwa [card_image_of_injective _ fi] at cap

omit [Fintype V] in
theorem mass_erase (G : SimpleGraph V) {v : V} (m : v ∈ S) :
    mass G (S.erase v) + 2 * (neighborsIn G S v).card = mass G S := by
  have row (x) (_ : x ∈ S.erase v) : (neighborsIn G S x).card =
      (neighborsIn G (S.erase v) x).card + if G.Adj v x then 1 else 0 := by
    have eq : neighborsIn G (S.erase v) x = (neighborsIn G S x).erase v := by
      ext u
      simp only [mem_neighbors,mem_erase,and_assoc]
    rw [eq]
    by_cases e : G.Adj v x
    · have t := mem_neighbors.mpr ⟨m,e.symm⟩
      rw [ite_eq_left e,card_erase_of_mem t]
      have := card_pos.mpr ⟨v,t⟩
      omega
    · rw [ite_eq_right e,erase_eq_of_notMem (by simp [mem_neighbors,show ¬ G.Adj x v from
        fun a => e a.symm]),add_zero]
  have same : (S.erase v).filter (G.Adj v) = neighborsIn G S v := by
    ext x
    simp only [mem_filter,mem_neighbors,mem_erase]
    exact ⟨fun a => ⟨a.1.2,a.2⟩,fun a => ⟨⟨a.2.ne.symm,a.1⟩,a.2⟩⟩
  have t := add_sum_erase S (fun x => (neighborsIn G S x).card) m
  rw [sum_congr rfl row,sum_add_distrib,← card_filter,same] at t
  unfold mass
  omega

omit [Fintype V] in
theorem Thin.lift_eight (h : Thin G S 8) (big : 7 * S.card < mass G S)
    (low : ∀ T ⊆ S, T.card + 1 = S.card → a ≤ mass G T) : a + 16 ≤ mass G S := by
  have x : ∃ v ∈ S, 8 ≤ (neighborsIn G S v).card := by
    by_contra! all
    have le := sum_le_sum (fun v m => Nat.le_of_lt_succ (all v m))
    rw [sum_const,smul_eq_mul,Nat.mul_comm] at le
    exact (not_le.mpr big) le
  obtain ⟨v,m,d⟩ := x
  have p := card_pos.mpr ⟨v,m⟩
  have t := low _ (erase_subset v S) (by rw [card_erase_of_mem m]; omega)
  have eq := mass_erase G m
  rw [Nat.le_antisymm (h.deg m) d] at eq
  omega


theorem Thin.mass35 (h : Thin G S 8) (n : S.card = 35)
    (ban : NoSparse 34 117 122) : 262 ≤ mass G S := by
  have lb := (edge_bounds 8 (by decide) h).2
  rw [n] at lb
  change 256 ≤ mass G S at lb
  apply h.lift_eight (a := 246) (by omega)
  intro T sub t
  have r := h.restrict sub
  have e : T.card = 34 := by omega
  apply ban.bound r e
  have c := (edge_bounds 8 (by decide) r).2
  rw [e] at c
  exact c

theorem ramsey_43_sparse (ban : NoSparse 34 117 122) (S : Finset V) :
    RamseyOn S 43 10 := by
  apply ramsey_of_saturated (k := 9)
  intro F U n h
  have irr : ¬ Uniform F U 9 := by
    intro full
    obtain ⟨_,eq⟩ := mass_even F U
    rw [full.count,n] at eq
    omega
  obtain ⟨v,m,small,le⟩ := h.toThin.choose_root irr
  have r := h.toThin.away m
  have sz := dual_size (G := F) m
  obtain ⟨lt,lb⟩ := edge_bounds 8 (by decide) r
  change (dual F U v).card < 37 at lt
  have cases : (dual F U v).card = 34 ∨ (dual F U v).card = 35 ∨
      (dual F U v).card = 36 := by omega
  rcases cases with e|e|e
  · rw [e] at lb
    have := ban.bound r e lb
    omega
  · have := r.mass35 e ban
    omega
  · rw [e] at lb
    change 280 ≤ mass F (dual F U v) at lb
    omega

theorem ramsey_44_sparse (ban : NoSparse 34 117 117) (S : Finset V) :
    RamseyOn S 44 10 := by
  apply ramsey_of_saturated (k := 9)
  intro F U n h
  have lb := (edge_bounds 9 (by decide) h.toThin).2
  rw [n] at lb
  change 396 ≤ mass F U at lb
  have reg : Uniform F U 9 := by
    intro v m
    have b := h.toThin.outside (singleton_subset_iff.mpr m)
    rw [n,card_singleton,sum_singleton] at b
    have := h.toThin.deg m
    omega
  obtain ⟨v,m⟩ := card_pos.mp (show 0 < U.card by omega)
  have q : (dual F U v).card = 34 := by
    have := dual_size (G := F) m
    have := reg v m
    omega
  have eq := h.toThin.mass_split m
  rw [reg.count,n,reg.rows,reg v m] at eq
  have := ban.bound (h.toThin.away m) q (by omega)
  omega

end Erdos151
