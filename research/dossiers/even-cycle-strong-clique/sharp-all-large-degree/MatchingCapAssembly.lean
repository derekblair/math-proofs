import MatchingCapRightEdge

namespace StrongCliqueWeighted.PairPaths

variable {V : Type*} [DecidableEq V]

def NoRightFanEdge (G : SimpleGraph (V × Bool)) (S : Finset V) : Prop :=
  ∀ x y z w : V × Bool, x.1 ∈ S → y.1 ∈ S → z.1 ∈ S → w.1 ∈ S →
    x.1 ≠ y.1 → x.1 ≠ z.1 → x.1 ≠ w.1 → y.1 ≠ z.1 → y.1 ≠ w.1 → z.1 ≠ w.1 →
    G.Adj x y → G.Adj x z → G.Adj x w → ¬G.Adj (mate y) (mate z)

theorem cycle_of_pair_fan_cases (G : SimpleGraph (V × Bool)) (S : Finset V)
    (hS : StrongPairs G S) (k : ℕ) (hk : 3 ≤ k) (hc : S.card = 2*k)
    (ht : NoPairTriangle G S) (hr : NoRightFanEdge G S) :
    ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  let T := S.erase a
  let vis := fun b : Bool ↦ T.filter (fun i ↦ ∃ c : Bool, G.Adj (a,b) (i,c))
  have hsub : T ⊆ vis false ∪ vis true := by
    intro i hi
    obtain ⟨hiA,hiS⟩ := Finset.mem_erase.mp hi
    obtain ⟨b,c,hA⟩ := hS.cross a ha i hiS hiA.symm
    cases b
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,c,hA⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,c,hA⟩)
  have hSum := (Finset.card_le_card hsub).trans (Finset.card_union_le (vis false) (vis true))
  have hTC : T.card = 2*k-1 := by rw [show T.card = S.card-1 from Finset.card_erase_of_mem ha,hc]
  have hb : ∃ b, k ≤ (vis b).card := by
    by_cases h : k ≤ (vis false).card
    · exact ⟨false,h⟩
    · exact ⟨true,by omega⟩
  obtain ⟨b,hb⟩ := hb
  let x : V × Bool := (a,b)
  let U := vis b
  let I := {i // i ∈ U}
  let f : V → Bool := fun i ↦ if G.Adj x (i,false) then false else true
  let u : I → V × Bool := fun i ↦ (i.val,f i.val)
  let v : I → V × Bool := fun i ↦ mate (u i)
  have huS (i : I) : i.val ∈ S :=
    (Finset.mem_erase.mp (Finset.mem_filter.mp i.property).1).2
  have hxa (i : I) : a ≠ i.val :=
    (Finset.mem_erase.mp (Finset.mem_filter.mp i.property).1).1.symm
  have hxaU (i : I) : G.Adj x (u i) := by
    obtain ⟨d,hd⟩ := (Finset.mem_filter.mp i.property).2
    by_cases hh : G.Adj x (i.val,false)
    · simpa [u,f,hh] using hh
    · cases d
      · exact (hh hd).elim
      · simpa [u,f,hh] using hd
  have hu : Function.Injective u := fun _ _ he ↦ Subtype.ext (congrArg Prod.fst he)
  have hv : Function.Injective v := fun _ _ he ↦ Subtype.ext (congrArg Prod.fst he)
  have hd (i j : I) : u i ≠ v j := by
    intro he
    have hj : i = j := Subtype.ext (congrArg Prod.fst he)
    subst j
    exact mate_ne (u i) he.symm
  have hUcard : k ≤ U.card := hb
  have hcross : ∀ i j : I, i ≠ j → G.Adj (v i) (u j) ∨ G.Adj (v j) (u i) := by
    intro i j hij
    have hij' : i.val ≠ j.val := fun he ↦ hij (Subtype.ext he)
    have hLeft := ht x (u i) (u j) ha (huS i) (huS j)
      (hxa i) (hxa j) hij' (hxaU i) (hxaU j)
    let U' := U.erase i.val
    have hjU : j.val ∈ U' := Finset.mem_erase.mpr ⟨hij'.symm,j.property⟩
    have hroom : 0 < (U'.erase j.val).card := by
      rw [Finset.card_erase_of_mem hjU,show U'.card = U.card - 1 from Finset.card_erase_of_mem i.property]
      omega
    obtain ⟨c,hc⟩ := Finset.card_pos.mp hroom
    obtain ⟨hnj,hh⟩ := Finset.mem_erase.mp hc
    obtain ⟨hni,hcU⟩ := Finset.mem_erase.mp hh
    let e : I := ⟨c,hcU⟩
    have hRight := hr x (u i) (u j) (u e) ha (huS i) (huS j) (huS e)
      (hxa i) (hxa j) (hxa e) hij' hni.symm hnj.symm (hxaU i) (hxaU j) (hxaU e)
    rcases cross_contact_of_pair G S hS (u i) (u j) (huS i) (huS j) hij'
      with hh | hh | hh | hh
    · exact (hLeft hh).elim
    · exact Or.inr hh.symm
    · exact Or.inl hh
    · exact (hRight hh).elim
  have hCI : k ≤ Fintype.card I := by simpa [I] using hUcard
  let l := (Finset.univ : Finset I).toList
  have hlen : (l.take k).length = k := by
    have hh : l.length = Fintype.card I := by simp [l]
    simp [List.length_take, Nat.min_eq_left (hh.symm ▸ hCI)]
  have hn : (l.take k).Nodup := (Finset.nodup_toList _).sublist (List.take_sublist _ _)
  obtain ⟨p,hp,hpL⟩ := cycle_of_semicomplete_spokes G u v hu hv hd
    (fun i ↦ hS.matched i.val (huS i) (f i.val)) hcross x
    (fun i ↦ pair_ne_of_label_ne (hxa i)) (fun i ↦ pair_ne_of_label_ne (hxa i))
    hxaU (l.take k) hn (by omega)
  exact ⟨x,p,hp,hpL.trans (congrArg (2*·) hlen)⟩

/-- The published matching-cycle theorem, for k≥4. -/
theorem cycle_of_exact_strong_pairs_large (G : SimpleGraph (V × Bool)) (S : Finset V)
    (k : ℕ) (hk : 4 ≤ k) (hc : S.card = 2*k) (hS : StrongPairs G S) :
    ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k := by
  classical
  by_contra hno
  apply hno
  exact cycle_of_pair_fan_cases G S hS k (by omega) hc
    (no_pair_triangle_of_no_cycle_large G S hS k hk hc hno)
    (no_right_fan_edge_large G S hS k hk hc hno)

theorem ambient_matching_cap_large {W : Type*} [DecidableEq W]
    (G H : SimpleGraph W) (hHG : H ≤ G) (hstrong : StrongSelection G H)
    (M : Finset (Sym2 W)) (hM : EdgeMatching H M)
    (k : ℕ) (hk : 4 ≤ k)
    (hno : ¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k) :
    M.card ≤ 2*k-1 :=
  matching_card_le_of_pair_cycle hHG hstrong M hM k (by omega)
    (fun B S hc hS ↦ cycle_of_exact_strong_pairs_large B S k hk hc hS) hno

/-- The 8(k−1) upper bound with no external matching premise, k≥4. -/
theorem sharp_coupled_large_no_matching_premise {W : Type*} [DecidableEq W] [Fintype W]
    (G H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) (hstrong : StrongSelection G H)
    (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M)
    (k Δ : ℕ) (hk : 4 ≤ k) (hD : 8*(k-1) ≤ Δ)
    (hno : ¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hd : ∀ a, G.degree a ≤ Δ) :
    H.edgeFinset.card + (2*k-1).choose 2 ≤ (2*k-1)*Δ :=
  sharp_coupled_linear_of_matching_cap G H hHG hstrong M hM k Δ
    (by omega) (ambient_matching_cap_large G H hHG hstrong M hM.1 k hk hno) hD hno hd

#print axioms ambient_matching_cap_large
#print axioms sharp_coupled_large_no_matching_premise
end StrongCliqueWeighted.PairPaths
