import MathProofs.ErdosGyarfas.DiameterFour.Rooted

/-!
# Two hubs: the deficit count at far roots and the top order (PR #140)

Let `G` have diameter at most four, two vertices `h ≠ k` of degree greater than three ("hubs")
and all other vertices cubic. A *W-root* is a vertex at distance at least three from both hubs
(the set `W` of `two-degree-four/N46-PROOF.md` and `mixed-hubs/PROOF.md`). At a W-root `x` the
deficit identity of `Deficit` reads

`n + 7 horiz₁ + 3 horiz₂ + horiz₃ + 10 b₂ + 4 b₃ + b₄ = 46 + t(x)`

(`wroot_identity`), where `t(x)` is the degree excess of the hubs at distance three from `x`: at
most `(deg h - 3) + (deg k - 3)`, at most `deg k - 3` if `h` is not at distance three, and zero
if neither hub is (`sum_excess_le_of_notMem`, `sum_excess_eq_zero_of_notMem`).

**Theorem** (`false_of_top_order`). The order is never `46 + (deg h - 3) + (deg k - 3)` (when
`deg h + deg k ≤ 14`). This is the argument of `N46-PROOF.md` at order `48` (two degree-four
hubs) and of `mixed-hubs/PROOF.md` at order `49` (degrees four and five): at that order every
W-root has all deficits zero and both hubs at distance three. A neighbour `y` of a W-root `x`
avoiding the two hubs' grandparents (`eq_of_dist_le_two`) is again a W-root, and it sees no hub
at distance three (`dist_ne_three`), so the order is smaller. No cycle hypothesis is used.

**Theorem** (`false_of_sub_two`). With no `C₈`, the order is not
`44 + (deg h - 3) + (deg k - 3)` (when `deg h + deg k ≤ 13`) provided every W-root sees a hub at
distance three. A W-root seeing one hub at distance three has a neighbour seeing neither
(`exists_nbr_four_four_of_one`); a W-root seeing both has a W-root neighbour, which then also
sees both, and one edge inside layer three cannot provide that (`eq_of_dist_three`).

**Corollary** (`false_of_mixed_47`). Mixed hubs (degrees four and five) at order `47` force a
`C₈`: there a W-root seeing no hub at distance three would give order at most `46`. This is the
order-`47` argument of `mixed-hubs/PROOF.md`; `TwoDegreeFour46` supplies the hypothesis `ht` for
two degree-four hubs at order `46`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour

open SimpleGraph Finset

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

section Excess

variable {h k : V}

/-- If `h` is not in `S`, the degree excess over `S` is at most that of `k`. -/
theorem sum_excess_le_of_notMem (hk : h ≠ k) (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3)
    {S : Finset V} (hS : h ∉ S) : ∑ u ∈ S, (G.degree u - 3) ≤ G.degree k - 3 := by
  classical
  have hsub : S ⊆ univ.erase h := fun u hu => mem_erase.mpr ⟨fun e => hS (e ▸ hu), mem_univ u⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _).trans (le_of_eq ?_)
  rw [sum_eq_single k]
  · intro b hb hbk
    rw [hcub b (mem_erase.mp hb).1 hbk, Nat.sub_self]
  · intro hk'
    exact absurd (mem_erase.mpr ⟨hk.symm, mem_univ k⟩) hk'

/-- If neither hub is in `S`, the degree excess over `S` is zero. -/
theorem sum_excess_eq_zero_of_notMem (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3)
    {S : Finset V} (hhS : h ∉ S) (hkS : k ∉ S) : ∑ u ∈ S, (G.degree u - 3) = 0 :=
  sum_eq_zero fun u hu => by
    rw [hcub u (fun e => hhS (e ▸ hu)) (fun e => hkS (e ▸ hu)), Nat.sub_self]

end Excess

section TwoHubs

variable {h k : V}

/-- **The deficit identity at a W-root.** -/
theorem wroot_identity (hdiam : DiamLE G 4) (hmin : ∀ v, 3 ≤ G.degree v)
    (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3) {x : V} (hxh : 3 ≤ G.dist h x)
    (hxk : 3 ≤ G.dist k x) :
    Fintype.card V + 7 * horiz G x 1 + 3 * horiz G x 2 + horiz G x 3 +
        10 * surplus G x 2 + 4 * surplus G x 3 + surplus G x 4 =
      46 + ∑ u ∈ layer G x 3, (G.degree u - 3) := by
  refine deficit_identity hdiam.1 (hdiam.2 x) (fun v hv => hcub v ?_ ?_) (fun v _ => hmin v)
  · rintro rfl
    rw [SimpleGraph.dist_comm] at hv
    omega
  · rintro rfl
    rw [SimpleGraph.dist_comm] at hv
    omega

/-- **A neighbour avoiding both grandparents.** At a root `x` with unique parents in layers
`2, 3`, if `x` is cubic and the hubs are at distance three from `x`, some neighbour of `x` is
at distance at least three from both hubs. -/
theorem exists_nbr_far_from_hubs (hconn : G.Connected) {x : V} (hx : G.degree x = 3)
    (b2 : surplus G x 2 = 0) (b3 : surplus G x 3 = 0) (hh : G.dist x h = 3)
    (hk3 : G.dist x k = 3) :
    ∃ y, G.Adj x y ∧ 3 ≤ G.dist y h ∧ 3 ≤ G.dist y k := by
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc, -⟩ := exists_three_nbrs hx
  have d : ∀ {y}, G.Adj x y → G.dist x y = 1 := fun hy => SimpleGraph.dist_eq_one_iff_adj.mpr hy
  have uh : ∀ {y y'}, G.Adj x y → G.Adj x y' → G.dist y h ≤ 2 → G.dist y' h ≤ 2 → y = y' :=
    fun hy hy' e e' => eq_of_dist_le_two hconn b2 b3 (d hy) (d hy') hh e e'
  have uk : ∀ {y y'}, G.Adj x y → G.Adj x y' → G.dist y k ≤ 2 → G.dist y' k ≤ 2 → y = y' :=
    fun hy hy' e e' => eq_of_dist_le_two hconn b2 b3 (d hy) (d hy') hk3 e e'
  by_contra hno
  have bad : ∀ {y}, G.Adj x y → G.dist y h ≤ 2 ∨ G.dist y k ≤ 2 := fun {y} hy => by
    by_contra hgood
    rw [not_or] at hgood
    exact hno ⟨y, hy, by omega, by omega⟩
  rcases bad ha with ea | ea <;> rcases bad hb with eb | eb <;> rcases bad hc with ec | ec
  · exact hab (uh ha hb ea eb)
  · exact hab (uh ha hb ea eb)
  · exact hac (uh ha hc ea ec)
  · exact hbc (uk hb hc eb ec)
  · exact hbc (uh hb hc eb ec)
  · exact hac (uk ha hc ea ec)
  · exact hab (uk ha hb ea eb)
  · exact hab (uk ha hb ea eb)

/-- **The top order.** With two hubs of degrees `dₕ, dₖ > 3` (`dₕ + dₖ ≤ 14`) and all other
vertices cubic, a graph of diameter at most four does not have order
`46 + (dₕ - 3) + (dₖ - 3)`. -/
theorem false_of_top_order (hdiam : DiamLE G 4) (hk : h ≠ k) (dh : 3 < G.degree h)
    (dk : 3 < G.degree k) (hsmall : G.degree h + G.degree k ≤ 14)
    (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3)
    (hn : Fintype.card V = 46 + (G.degree h - 3) + (G.degree k - 3)) : False := by
  have hmin := min_degree_of_two_hubs dh.le dk.le hcub
  have hx := sum_excess_two hk hcub
  have bh := card_ball_two_add_le hdiam.1 hmin h
  have bk := card_ball_two_add_le hdiam.1 hmin k
  obtain ⟨x, hxh, hxk⟩ := exists_far (G := G) h k (by omega)
  have ix := wroot_identity hdiam hmin hcub hxh hxk
  have tx := (sum_excess_le (G := G) (layer G x 3)).trans (le_of_eq hx)
  -- all deficits vanish at `x`, and both hubs are at distance three from `x`
  have hhx : G.dist x h = 3 := by
    by_contra hne
    have := sum_excess_le_of_notMem hk hcub (S := layer G x 3) (fun hm => hne (mem_layer.mp hm))
    omega
  have hkx : G.dist x k = 3 := by
    by_contra hne
    have := sum_excess_le_of_notMem hk.symm (fun v hv hv' => hcub v hv' hv) (S := layer G x 3)
      (fun hm => hne (mem_layer.mp hm))
    omega
  have h1 : horiz G x 1 = 0 := by omega
  have h2 : horiz G x 2 = 0 := by omega
  have h3 : horiz G x 3 = 0 := by omega
  have b2 : surplus G x 2 = 0 := by omega
  have b3 : surplus G x 3 = 0 := by omega
  have xcub : G.degree x = 3 := hcub x (by rintro rfl; simp at hxh) (by rintro rfl; simp at hxk)
  obtain ⟨y, hxy, hyh, hyk⟩ := exists_nbr_far_from_hubs hdiam.1 xcub b2 b3 hhx hkx
  have dy : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
  -- `y` is a W-root that does not see `h` at distance three
  have hyh3 : G.dist y h ≠ 3 := dist_ne_three hdiam.1 h1 h2 h3 dy hhx
  rw [SimpleGraph.dist_comm] at hyh hyk
  have iy := wroot_identity hdiam hmin hcub hyh hyk
  have ty := sum_excess_le_of_notMem hk hcub (S := layer G y 3) (fun hm => hyh3 (mem_layer.mp hm))
  omega

/-- **One hub at distance three.** At a W-root `x` seeing `h` but not `k` at distance three, if
the order is `44 + (deg h - 3) + (deg k - 3)` then every deficit but `b₄` vanishes at `x`, so
(`exists_nbr_four_four`) some neighbour of `x` is at distance four from both hubs. -/
theorem exists_nbr_four_four_of_one (hdiam : DiamLE G 4) (hk : h ≠ k) (dh : 3 < G.degree h)
    (dk : 3 < G.degree k) (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3)
    (no8 : ¬HasCycleOfLength G 8)
    (hn : Fintype.card V + 2 = 46 + (G.degree h - 3) + (G.degree k - 3)) {x : V}
    (hxh : 3 ≤ G.dist h x) (hxk : 3 ≤ G.dist k x) (e3 : G.dist x h = 3)
    (e3' : G.dist x k ≠ 3) : ∃ w, G.Adj x w ∧ G.dist w h = 4 ∧ G.dist w k = 4 := by
  have hmin := min_degree_of_two_hubs dh.le dk.le hcub
  have ix := wroot_identity hdiam hmin hcub hxh hxk
  have tx := sum_excess_le_of_notMem hk.symm (fun v hv hv' => hcub v hv' hv)
    (S := layer G x 3) (fun hm => e3' (mem_layer.mp hm))
  have hne := horiz_ne_one (G := G) x 3
  have h1 : horiz G x 1 = 0 := by omega
  have h2 : horiz G x 2 = 0 := by omega
  have h3 : horiz G x 3 = 0 := by omega
  have b2 : surplus G x 2 = 0 := by omega
  have b3 : surplus G x 3 = 0 := by omega
  have xcub : G.degree x = 3 := hcub x (by rintro rfl; simp at hxh) (by rintro rfl; simp at hxk)
  have ek : G.dist x k = 4 := by
    have := hdiam.2 x k
    rw [SimpleGraph.dist_comm] at hxk
    omega
  exact exists_nbr_four_four hdiam.1 hdiam.2 xcub h1 h2 h3 b2 b3 no8 e3 ek

/-- **Order two below the top.** With two hubs of degrees `dₕ, dₖ > 3` (`dₕ + dₖ ≤ 13`), all
other vertices cubic, diameter at most four and no `C₈`, the order is not
`44 + (dₕ - 3) + (dₖ - 3)` if every W-root sees a hub at distance three (`ht`).

A W-root seeing exactly one hub at distance three has a neighbour seeing neither
(`exists_nbr_four_four_of_one`), so by `ht` every W-root sees both. At such a root `x` the
deficits are at most `2`: no edge inside layers `1, 2`, unique parents in layers `2, 3` and at
most one edge inside layer three. A neighbour `c` of `x` avoiding the hubs' grandparents
(`exists_nbr_far_from_hubs`) is again a W-root, so it sees both hubs at distance three, which one
edge inside layer three of `x` cannot provide (`eq_of_dist_three`). -/
theorem false_of_sub_two (hdiam : DiamLE G 4) (hk : h ≠ k) (dh : 3 < G.degree h)
    (dk : 3 < G.degree k) (hsmall : G.degree h + G.degree k ≤ 13)
    (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3) (no8 : ¬HasCycleOfLength G 8)
    (hn : Fintype.card V + 2 = 46 + (G.degree h - 3) + (G.degree k - 3))
    (ht : ∀ x, 3 ≤ G.dist h x → 3 ≤ G.dist k x → G.dist x h = 3 ∨ G.dist x k = 3) :
    False := by
  have hmin := min_degree_of_two_hubs dh.le dk.le hcub
  have hx := sum_excess_two hk hcub
  have hcub' : ∀ v, v ≠ k → v ≠ h → G.degree v = 3 := fun v hv hv' => hcub v hv' hv
  have four : ∀ w, G.dist w h = 4 → G.dist w k = 4 → False := fun w wh wk => by
    rw [SimpleGraph.dist_comm] at wh wk
    rcases ht w (by omega) (by omega) with e | e <;> rw [SimpleGraph.dist_comm] at e <;> omega
  have one : ∀ x, 3 ≤ G.dist h x → 3 ≤ G.dist k x → G.dist x h = 3 → G.dist x k = 3 := by
    intro x hxh hxk e
    by_contra e'
    obtain ⟨w, -, wh, wk⟩ :=
      exists_nbr_four_four_of_one hdiam hk dh dk hcub no8 hn hxh hxk e e'
    exact four w wh wk
  have one' : ∀ x, 3 ≤ G.dist h x → 3 ≤ G.dist k x → G.dist x k = 3 → G.dist x h = 3 := by
    intro x hxh hxk e
    by_contra e'
    obtain ⟨w, -, wk, wh⟩ :=
      exists_nbr_four_four_of_one hdiam hk.symm dk dh hcub' no8 (by omega) hxk hxh e e'
    exact four w wh wk
  have both : ∀ x, 3 ≤ G.dist h x → 3 ≤ G.dist k x → G.dist x h = 3 ∧ G.dist x k = 3 := by
    intro x hxh hxk
    rcases ht x hxh hxk with e | e
    · exact ⟨e, one x hxh hxk e⟩
    · exact ⟨one' x hxh hxk e, e⟩
  have bh := card_ball_two_add_le hdiam.1 hmin h
  have bk := card_ball_two_add_le hdiam.1 hmin k
  obtain ⟨x, hxh, hxk⟩ := exists_far (G := G) h k (by omega)
  obtain ⟨ehx, ekx⟩ := both x hxh hxk
  have ix := wroot_identity hdiam hmin hcub hxh hxk
  have tx := (sum_excess_le (G := G) (layer G x 3)).trans (le_of_eq hx)
  have h1 : horiz G x 1 = 0 := by omega
  have h2 : horiz G x 2 = 0 := by omega
  have h3 : horiz G x 3 ≤ 2 := by omega
  have b2 : surplus G x 2 = 0 := by omega
  have b3 : surplus G x 3 = 0 := by omega
  have xcub : G.degree x = 3 := hcub x (by rintro rfl; simp at hxh) (by rintro rfl; simp at hxk)
  obtain ⟨c, hxc, hch, hck⟩ := exists_nbr_far_from_hubs hdiam.1 xcub b2 b3 ehx ekx
  rw [SimpleGraph.dist_comm] at hch hck
  obtain ⟨ech, eck⟩ := both c hch hck
  exact hk (eq_of_dist_three hdiam.1 h1 h2 h3 (SimpleGraph.dist_eq_one_iff_adj.mpr hxc) ehx ekx
    ech eck)

/-- **Mixed hubs, order `47`** (`mixed-hubs/PROOF.md`). With one vertex of degree four, one of
degree five and all others cubic, a graph of diameter at most four and order `47` has a `C₈`:
at order `47` a W-root seeing no hub at distance three would have order at most `46`. -/
theorem false_of_mixed_47 (hdiam : DiamLE G 4) (dh : G.degree h = 4) (dk : G.degree k = 5)
    (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3) (no8 : ¬HasCycleOfLength G 8)
    (hn : Fintype.card V = 47) : False := by
  have hk : h ≠ k := by rintro rfl; omega
  have hmin := min_degree_of_two_hubs (by omega) (by omega) hcub
  refine false_of_sub_two hdiam hk (by omega) (by omega) (by omega) hcub no8 (by omega) ?_
  intro x hxh hxk
  by_contra hne
  rw [not_or] at hne
  have := wroot_identity hdiam hmin hcub hxh hxk
  have := sum_excess_eq_zero_of_notMem hcub (S := layer G x 3)
    (fun hm => hne.1 (mem_layer.mp hm)) (fun hm => hne.2 (mem_layer.mp hm))
  omega

end TwoHubs

end MathProofs.ErdosGyarfas.DiameterFour
