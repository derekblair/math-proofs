import MathProofs.C10StrongClique.Six.Outside

/-! Seven vertices span at most 16 or 20 selected edges at the two caps. In the graph
outside such a set all degrees are at most two and all edges intersect. -/

namespace C10Profile.Six
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem exists_edge {S : Finset V} (h : 0 < edges H S) :
    ∃ x ∈ S, ∃ y ∈ S, H.Adj x y := by
  have t := twice H S
  obtain ⟨x,a,b⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ v ∈ S, num H S v ≠ 0 by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero b)
  exact ⟨x,a,y,(mem_inter.mp hy).2,(H.mem_neighborFinset _ _).mp (mem_inter.mp hy).1⟩

theorem remove (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) (x : V) (hx : x ∈ S) :
    edges H S = edges H (S.erase x) + num H S x := by
  have t := add H (S.erase x) x (notMem_erase x S)
  rw [insert_erase hx] at t
  have m : H.neighborFinset x ∩ S.erase x = H.neighborFinset x ∩ S := by
    ext y
    simp only [mem_inter,mem_erase,mem_neighborFinset]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.ne.symm,h.2⟩⟩
  simpa [num,m] using t

theorem seven_set {Δ : ℕ} (e : Example G H Δ) (S : Finset V) (n : S.card ≤ 7) : edges H S ≤ 4*Δ-8 := by
  by_contra! large
  have caps := e.caps
  have up := Nat.mul_le_mul_right Δ n
  have rich : 4*Δ-7 ≤ edges H S := by omega
  have l := lower e S
  have budget := cut_limit G e.cap S
  have pay := cut_limit H e.bound S
  have total' := total H S
  rw [e.count] at total'
  have need : 4 ≤ edges H Sᶜ := by omega
  have m (x : V) (hx : x ∈ Sᶜ) : num H Sᶜ x ≤ 2 := by
    by_contra! bad
    have c := out_cap e S x
    have b := load e S (mem_compl.mp hx) (.inl ⟨n,rich⟩)
    have z := Nat.mul_le_mul_right (Δ-1 - num G S x) (show 3 ≤ num H Sᶜ x from bad)
    omega
  obtain ⟨x,hx,y,hy,xy⟩ := exists_edge (show 0 < edges H Sᶜ by omega)
  have p := remove H Sᶜ x hx
  have q := remove H (Sᶜ.erase x) y (mem_erase.mpr ⟨xy.ne.symm,hy⟩)
  have a := m x hx
  have b := m y hy
  have diff : num H (Sᶜ.erase x) y + 1 = num H Sᶜ y := by
    unfold num
    rw [inter_erase,card_erase_add_one]
    exact mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr xy.symm,hx⟩
  obtain ⟨z,hz,w,hw,zw⟩ := exists_edge (show 0 < edges H ((Sᶜ.erase x).erase y) by omega)
  simp only [mem_erase] at hz hw
  have c := needs e S (mem_compl.mp hx) (mem_compl.mp hy) xy (.inl ⟨n,rich⟩)
  have d := needs e S (mem_compl.mp hz.2.2) (mem_compl.mp hw.2.2) zw (.inl ⟨n,rich⟩)
  have t := sum_le_sum_of_subset (f := num G S) (show ({z,w,x,y} : Finset V) ⊆ Sᶜ by
    simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨hz.2.2,hw.2.2,hx,hy⟩)
  simp [hz.1,hz.2.1,hw.1,hw.2.1,xy.ne,zw.ne] at t
  omega

end C10Profile.Six
