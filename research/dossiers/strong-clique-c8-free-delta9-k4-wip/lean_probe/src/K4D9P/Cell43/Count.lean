module

public import K4D9P.Cell43.Setup
public import K4D10M.K7Count

/-!
K4D9P.Cell43.Count — counting lemmas for the (4,3) cell (bridge item B5; Δ = 9 port of K4D10G.Cell43.Count for phase B1; native, Neon review pending).
`acct`: `|C| ≤ (6 − |F|) + Σ_x n_x + e(H − U)`. `count_gen`: `e(H − U)` equals the popcount of a pair-mask of a
labelling that contains every edge avoiding `U`. `avoid_le_choose`: `e(H − U) ≤ C(|W|, 2)`. `hiso_of`: every labelled
vertex of `W` has a C-neighbour in `W`. `k7c_cell`: `e(H − U) ≥ 18` on a 7-set `W` gives `|C| ≤ 42` (Lemma K7C).
-/

@[expose] public section
namespace K4D9P.Cell43
open SimpleGraph KGen K4D9C K4D10M K4D9P

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem zip_map_filter {α : Type*} (f : α → Bool) : ∀ l : List α,
    ((l.zip (l.map f)).filter fun pb => !pb.2).map Prod.fst = l.filter fun a => !f a
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
    cases f a <;> simp [zip_map_filter f l]

theorem popc_card (m : Nat) : ∀ n, popc n m = ((Finset.range n).filter fun p => mem m p = true).card
  | 0 => rfl
  | n + 1 => by
    rw [popc, popc_card m n, Finset.range_add_one, Finset.filter_insert]
    split
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp

section
variable (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
  (U : Finset V)

theorem acct [DecidableRel (edgeInducedGraph G C hC).Adj] (uu : Nat → V) (huU : ∀ x < 4, uu x ∈ U)
    (hUu : ∀ v ∈ U, ∃ x < 4, uu x = v) :
    C.card ≤ (6 - (Fof6 (pat G uu)).length) +
      (nC (edgeInducedGraph G C hC) uu 0 + nC (edgeInducedGraph G C hC) uu 1 + nC (edgeInducedGraph G C hC) uu 2 +
        nC (edgeInducedGraph G C hC) uu 3) + (C.filter fun e => ∀ v ∈ e, v ∉ U).card := by
  have hUs : Uset uu = U := by
    ext v; unfold Uset; rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact huU x (Finset.mem_range.1 hx)
    · intro hv; obtain ⟨x, hx, rfl⟩ := hUu v hv; exact ⟨x, Finset.mem_range.2 hx, rfl⟩
  let Gin := UP.filter fun p => decide (G.Adj (uu p.1) (uu p.2))
  have hF : Fof6 (pat G uu) = UP.filter fun p => !decide (G.Adj (uu p.1) (uu p.2)) := zip_map_filter _ UP
  have hlen : Gin.length + (Fof6 (pat G uu)).length = 6 := by
    rw [hF]; have := List.length_eq_length_filter_add (l := UP) (fun p => decide (G.Adj (uu p.1) (uu p.2)))
    simp only [UP, List.length_cons, List.length_nil] at this ⊢
    exact this.symm
  let Cin := C.filter fun e => ∀ v ∈ e, v ∈ U
  let Ccr := C.filter fun e => (∃ v ∈ e, v ∈ U) ∧ ∃ v ∈ e, v ∉ U
  set Cout := C.filter (fun e => ∀ v ∈ e, v ∉ U) with hCout
  have hsplit : C ⊆ Cin ∪ Ccr ∪ Cout := by
    intro e he
    by_cases h1 : ∀ v ∈ e, v ∈ U
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨he, h1⟩))
    · by_cases h2 : ∀ v ∈ e, v ∉ U
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨he, h2⟩)
      · push Not at h1 h2
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨he, h2, h1⟩))
  have hin : Cin.card ≤ Gin.length := by
    refine (Finset.card_le_card ?_).trans ((Gin.map fun p => s(uu p.1, uu p.2)).toFinset_card_le.trans
      (by rw [List.length_map]))
    intro e he
    obtain ⟨heC, hall⟩ := Finset.mem_filter.1 he
    rw [List.mem_toFinset, List.mem_map]
    induction e using Sym2.ind with
    | _ a b =>
      have hG : G.Adj a b := hC _ heC
      obtain ⟨i, hi, rfl⟩ := hUu a (hall a (Sym2.mem_mk_left a b))
      obtain ⟨j, hj, rfl⟩ := hUu b (hall b (Sym2.mem_mk_right _ b))
      have hij : i ≠ j := fun h => by subst h; exact G.loopless.irrefl _ hG
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · refine ⟨(i, j), List.mem_filter.2 ⟨?_, by simpa using hG⟩, rfl⟩
        simp only [UP, List.mem_cons, Prod.mk.injEq, List.not_mem_nil]; omega
      · refine ⟨(j, i), List.mem_filter.2 ⟨?_, by simpa using hG.symm⟩, Sym2.eq_swap⟩
        simp only [UP, List.mem_cons, Prod.mk.injEq, List.not_mem_nil]; omega
  have hcr : Ccr.card ≤ ∑ x ∈ Finset.range 4, nC (edgeInducedGraph G C hC) uu x := by
    refine (Finset.card_le_card (t := (Finset.range 4).biUnion fun x =>
      (((edgeInducedGraph G C hC).neighborFinset (uu x)) \ Uset uu).image fun w => s(uu x, w)) ?_).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x _ => Finset.card_image_le))
    intro e he
    obtain ⟨heC, ⟨v, hv, hvU⟩, ⟨w, hw, hwU⟩⟩ := Finset.mem_filter.1 he
    rw [Finset.mem_biUnion]
    obtain ⟨x, hx, rfl⟩ := hUu v hvU
    have hne : uu x ≠ w := fun h => hwU (h ▸ hvU)
    have he' : e = s(uu x, w) := (Sym2.mem_and_mem_iff hne).1 ⟨hv, hw⟩
    subst he'
    refine ⟨x, Finset.mem_range.2 hx, Finset.mem_image.2 ⟨w, Finset.mem_sdiff.2 ⟨?_, by rw [hUs]; exact hwU⟩, rfl⟩⟩
    rw [SimpleGraph.mem_neighborFinset]; exact heC
  have hsum : ∑ x ∈ Finset.range 4, nC (edgeInducedGraph G C hC) uu x = nC (edgeInducedGraph G C hC) uu 0 +
      nC (edgeInducedGraph G C hC) uu 1 + nC (edgeInducedGraph G C hC) uu 2 + nC (edgeInducedGraph G C hC) uu 3 := by
    simp [Finset.sum_range_succ]
  have h1 := Finset.card_le_card hsplit
  have h2 := Finset.card_union_le (Cin ∪ Ccr) Cout
  have h3 := Finset.card_union_le Cin Ccr
  omega

theorem count_gen (e : Nat → V) (q n : Nat) (pp : Nat → Nat × Nat)
    (hlt : ∀ p < n, (pp p).1 < (pp p).2 ∧ (pp p).2 < q) (hpinj : ∀ p < n, ∀ p' < n, pp p = pp p' → p = p')
    (hcov : ∀ a < q, ∀ b < q, a < b → ∃ p < n, pp p = (a, b)) (hloop : ∀ v, s(v, v) ∉ C) (einj : ∀ a < q, ∀ b < q, e a = e b → a = b)
    (hW : ∀ v w, s(v, w) ∈ C → v ∉ U → w ∉ U → ∃ a < q, e a = v) (heU : ∀ a < q, e a ∉ U) (m : Nat)
    (hm : ∀ p, mem m p = true ↔ p < n ∧ s(e (pp p).1, e (pp p).2) ∈ C) :
    (C.filter fun e => ∀ v ∈ e, v ∉ U).card = popc n m := by
  rw [popc_card]
  symm
  refine Finset.card_bij (fun p _ => s(e (pp p).1, e (pp p).2)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpn, hpC⟩ := (hm p).1 (Finset.mem_filter.1 hp).2
    have := hlt p hpn
    refine Finset.mem_filter.2 ⟨hpC, fun v hv => ?_⟩
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact heU _ (by omega)
    · exact heU _ (by omega)
  · intro p hp p' hp' h
    have hpn := Finset.mem_range.1 (Finset.mem_filter.1 hp).1
    have hpn' := Finset.mem_range.1 (Finset.mem_filter.1 hp').1
    have l1 := hlt p hpn; have l2 := hlt p' hpn'
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have a1 := einj _ (by omega) _ (by omega) h1
      have a2 := einj _ (by omega) _ (by omega) h2
      exact hpinj p hpn p' hpn' (Prod.ext a1 a2)
    · have a1 := einj _ (by omega) _ (by omega) h1
      have a2 := einj _ (by omega) _ (by omega) h2
      omega
  · intro x hx
    obtain ⟨hxC, hall⟩ := Finset.mem_filter.1 hx
    induction x using Sym2.ind with
    | _ v w =>
      have hv := hall v (Sym2.mem_mk_left v w)
      have hw := hall w (Sym2.mem_mk_right v w)
      obtain ⟨a, ha, rfl⟩ := hW v w hxC hv hw
      obtain ⟨b, hb, rfl⟩ := hW w (e a) (by rw [Sym2.eq_swap]; exact hxC) hw hv
      have hab : a ≠ b := fun h => by
        subst h; exact hloop _ hxC
      rcases Nat.lt_or_gt_of_ne hab with h | h
      · obtain ⟨p, hp, hpe⟩ := hcov a ha b hb h
        refine ⟨p, Finset.mem_filter.2 ⟨Finset.mem_range.2 hp, (hm p).2 ⟨hp, by rw [hpe]; exact hxC⟩⟩, by rw [hpe]⟩
      · obtain ⟨p, hp, hpe⟩ := hcov b hb a ha h
        refine ⟨p, Finset.mem_filter.2 ⟨Finset.mem_range.2 hp, (hm p).2 ⟨hp, by rw [hpe, Sym2.eq_swap]; exact hxC⟩⟩,
          by rw [hpe, Sym2.eq_swap]⟩

theorem avoid_le_choose (hloop : ∀ v, s(v, v) ∉ C) : (C.filter fun e => ∀ v ∈ e, v ∉ U).card ≤ (Wset C U).card.choose 2 := by
  have hsub : (C.filter fun e => ∀ v ∈ e, v ∉ U) ⊆ (Wset C U).sym2 \ (Wset C U).image fun a => s(a, a) := by
    intro x hx
    obtain ⟨hxC, hall⟩ := Finset.mem_filter.1 hx
    induction x using Sym2.ind with
    | _ v w =>
      have hv := hall v (Sym2.mem_mk_left v w)
      have hw := hall w (Sym2.mem_mk_right v w)
      refine Finset.mem_sdiff.2 ⟨Finset.mk_mem_sym2_iff.2 ⟨?_, ?_⟩, ?_⟩
      · exact mem_Wset.2 ⟨hv, w, hw, hxC⟩
      · exact mem_Wset.2 ⟨hw, v, hv, by rw [Sym2.eq_swap]; exact hxC⟩
      · intro h
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
        have hvw : v = w := by
          rcases Sym2.eq_iff.1 ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2]
        subst hvw; exact hloop _ hxC
  have hd : (Wset C U).image (fun a => s(a, a)) ⊆ (Wset C U).sym2 := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mk_mem_sym2_iff.2 ⟨ha, ha⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hd, Finset.card_sym2,
    Finset.card_image_of_injective _ (fun a b h => by simpa using h)] at h1
  have : ((Wset C U).card + 1).choose 2 = (Wset C U).card + (Wset C U).card.choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  omega

theorem hiso_of [DecidableRel (edgeInducedGraph G C hC).Adj] (e : Nat → V) (q : Nat)
    (eW : ∀ a < q, e a ∈ Wset C U) (We : ∀ v ∈ Wset C U, ∃ a < q, e a = v) :
    ∀ a < q, ∃ b < q, (edgeInducedGraph G C hC).Adj (e a) (e b) := by
  intro a ha
  obtain ⟨haU, w, hwU, hw⟩ := mem_Wset.1 (eW a ha)
  have hwW : w ∈ Wset C U := mem_Wset.2 ⟨hwU, e a, haU, by rw [Sym2.eq_swap]; exact hw⟩
  obtain ⟨b, hb, rfl⟩ := We w hwW
  exact ⟨b, hb, hw⟩

theorem wset_cover (v w : V) (h : s(v, w) ∈ C) (hv : v ∉ U) (hw : w ∉ U) : v ∈ Wset C U :=
  mem_Wset.2 ⟨hv, w, hw, h⟩

theorem wset_notU {v : V} (h : v ∈ Wset C U) : v ∉ U := (mem_Wset.1 h).1

end

end K4D9P.Cell43
end
