module

public import K4D9B.Att
public import K4D9B.SCB
public import K4D10M.SL
public import K4D10M.Bridge
public import K4D10G.Cell43.Setup
public import K4D9B.Emb9

/-!
K4D9B.Lab — labelled copies of bank graphs and attachment soundness at the graph level (B3 item 4 `AttSound`;
DESIGN_REST_NEON §5.3; native, Neon review pending).
`Lab N H Q e T`: `e` labels the finset `Q` bijectively by `0..N-1` and `H.Adj (e x) (e y) ↔ has T x y` there.
* `Lab.relabel`: transport along an `isoB N T T' p` certificate (`.iso`).
* `Lab.c8`: a `c8B` certificate gives `cycleGraph 8 ⊑ G` when `H ≤ G` (`.c8`).
* `Lab.deg`: a vertex of `T`-degree > 9 gives a vertex of `G`-degree > 9 (`.deg`).
* `Lab.d7`: 7 labels spanning ≥ 18 `T`-edges violate 7-sparsity of `C` (`.d7`).
* `has_child`, `Lab.extend`: adding a vertex `v ∉ Q` with label `n` and neighbour labels `Nb` gives `child n P Nb`.
-/

@[expose] public section
namespace K4D9B.L
open SimpleGraph KGen K4D10F K4D10S.CS K4D10M K4D9B

variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

/-- `e` labels `Q` by `0..N-1` and carries `H` on `Q` to the Bool graph `T` -/
def Lab (N : ℕ) (H : SimpleGraph V) (Q : Finset V) (e : ℕ → V) (T : ℕ) : Prop :=
  (∀ i < N, e i ∈ Q) ∧ (∀ i < N, ∀ j < N, e i = e j → i = j) ∧ (∀ v ∈ Q, ∃ i < N, e i = v) ∧
    ∀ x < N, ∀ y < N, (H.Adj (e x) (e y) ↔ has T x y = true)

theorem getD_mem' {c : List ℕ} {i : ℕ} (hi : i < c.length) : c.getD i 0 ∈ c := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _

theorem perm_surj (N : ℕ) (p : List ℕ) (hl : p.length = N) (hnd : p.Nodup) (hlt : ∀ x ∈ p, x < N) :
    ∀ j < N, ∃ i < N, p.getD i 0 = j := by
  intro j hj
  have hsub : p.toFinset ⊆ Finset.range N := fun x hx => Finset.mem_range.2 (hlt x (List.mem_toFinset.1 hx))
  have hc : p.toFinset.card = N := by rw [List.toFinset_card_of_nodup hnd, hl]
  have heq : p.toFinset = Finset.range N := Finset.eq_of_subset_of_card_le hsub (by simp [hc])
  have hm : j ∈ p := List.mem_toFinset.1 (heq ▸ Finset.mem_range.2 hj)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  exact ⟨i, by omega, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl⟩

/-- `.iso`: transport a labelling along an `isoB N` certificate -/
theorem Lab.relabel {N : ℕ} {H : SimpleGraph V} {Q : Finset V} {e : ℕ → V} {T T' : ℕ} {p : List ℕ}
    (hL : Lab N H Q e T) (hiso : isoB N T T' p = true) : ∃ e', Lab N H Q e' T' := by
  classical
  obtain ⟨heQ, heinj, hesurj, hadj⟩ := hL
  unfold isoB at hiso
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hiso
  obtain ⟨⟨⟨hl, hndB⟩, hlt⟩, hh⟩ := hiso
  have hnd := nodup_of_nodupB p hndB
  have hget : ∀ i < N, p.getD i 0 < N := fun i hi => hlt _ (getD_mem' (by omega))
  have hinj : ∀ i < N, ∀ j < N, p.getD i 0 = p.getD j 0 → i = j := by
    intro i hi j hj h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)] at h
    exact (List.Nodup.getElem_inj_iff hnd).1 (by simpa using h)
  have hsurj := perm_surj N p hl hnd hlt
  let q : ℕ → ℕ := fun j => if h : j < N then Classical.choose (hsurj j h) else j
  have hq : ∀ j < N, q j < N ∧ p.getD (q j) 0 = j := fun j hj => by
    simp only [q, dif_pos hj]; exact Classical.choose_spec (hsurj j hj)
  refine ⟨fun j => e (q j), fun i hi => heQ _ (hq i hi).1, fun i hi j hj h => ?_, fun v hv => ?_, fun x hx y hy => ?_⟩
  · have := heinj _ (hq i hi).1 _ (hq j hj).1 h
    rw [← (hq i hi).2, ← (hq j hj).2, this]
  · obtain ⟨i, hi, rfl⟩ := hesurj v hv
    refine ⟨p.getD i 0, hget i hi, ?_⟩
    have h1 := hq _ (hget i hi)
    show e (q (p.getD i 0)) = e i
    rw [hinj _ h1.1 _ hi h1.2]
  · have h2 := hh (q x) (hq x hx).1 (q y) (hq y hy).1
    rw [(hq x hx).2, (hq y hy).2] at h2
    rw [← h2]
    exact hadj _ (hq x hx).1 _ (hq y hy).1

/-- `.c8`: an 8-cycle certificate of `T` is an 8-cycle of `G ⊇ H` -/
theorem Lab.c8 {N : ℕ} {G H : SimpleGraph V} {Q : Finset V} {e : ℕ → V} {T : ℕ} {c : List ℕ}
    (hL : Lab N H Q e T) (hHG : H ≤ G) (h : c8B N T c = true) : cycleGraph 8 ⊑ G := by
  obtain ⟨-, heinj, -, hadj⟩ := hL
  simp only [c8B, witOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨⟨⟨hl, hndB⟩, hlt⟩, hw⟩, h01⟩ := h
  have hnd := nodup_of_nodupB c hndB
  match c, hl, hnd, hlt, hw, h01 with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _, hnd, hlt, hw, h01 =>
    have hl' : ∀ y ∈ [a0, a1, a2, a3, a4, a5, a6, a7], y < N := hlt
    have hE : ∀ a ∈ [a0, a1, a2, a3, a4, a5, a6, a7], ∀ b ∈ [a0, a1, a2, a3, a4, a5, a6, a7],
        has T a b = true → G.Adj (e a) (e b) := fun a ha b hb hab => hHG ((hadj a (hl' a ha) b (hl' b hb)).2 hab)
    have hm := hnd.map_on (f := e) (fun y hy z hz h => heinj y (hl' y hy) z (hl' z hz) h)
    simp only [List.map_cons, List.map_nil] at hm
    have w := fun i hi => hw i hi
    simp only [List.getD_cons_succ, List.getD_cons_zero] at h01
    exact c8_list G _ _ _ _ _ _ _ _ hm (hE _ (by simp) _ (by simp) h01)
      (hE _ (by simp) _ (by simp) (by simpa using w 0 (by omega)))
      (hE _ (by simp) _ (by simp) (by simpa using w 1 (by omega)))
      (hE _ (by simp) _ (by simp) (by simpa using w 2 (by omega)))
      (hE _ (by simp) _ (by simp) (by simpa using w 3 (by omega)))
      (hE _ (by simp) _ (by simp) (by simpa using w 4 (by omega)))
      (hE _ (by simp) _ (by simp) (by simpa using w 5 (by omega)))
      (hE _ (by simp) _ (by simp) (by simpa using w 6 (by omega)))

/-- `.deg`: a vertex of `T`-degree > 9 among the labels is a vertex of `G`-degree > 9 -/
theorem Lab.deg {N : ℕ} {G H : SimpleGraph V} [DecidableRel G.Adj] {Q : Finset V} {e : ℕ → V} {T v : ℕ}
    (hL : Lab N H Q e T) (hHG : H ≤ G) (hv : v < N) (h : 9 < K4D10S.CS.deg N T v) : 9 < G.degree (e v) := by
  classical
  obtain ⟨-, heinj, -, hadj⟩ := hL
  have hcount : K4D10S.CS.deg N T v = ((Finset.range N).filter (fun w => has T v w = true)).card := by
    unfold K4D10S.CS.deg; rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    congr 1; ext w; simp
  refine lt_of_lt_of_le h ?_
  rw [hcount, ← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn e (fun w hw => ?_) (fun a ha b hb hab => ?_)
  · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hw
    rw [Finset.mem_coe, mem_neighborFinset]
    exact hHG ((hadj v hv w hw.1).2 hw.2)
  · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
    exact heinj a ha.1 b hb.1 hab

/-- `.d7`: 7 distinct labels spanning ≥ 18 `T`-edges contradict 7-sparsity -/
theorem Lab.d7 {N : ℕ} {G : SimpleGraph V} {C : Finset (Sym2 V)} (hCG : ∀ x ∈ C, x ∈ G.edgeSet) {Q : Finset V}
    {e : ℕ → V} {T : ℕ} (hL : Lab N (edgeInducedGraph G C hCG) Q e T)
    (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) {s : List ℕ} (hlen : s.length = 7)
    (hnd : nodupB s = true) (hlt : ∀ x ∈ s, x < N) (h : 18 ≤ ec7 T s) : False := by
  classical
  obtain ⟨-, heinj, -, hadj⟩ := hL
  have hnd' := nodup_of_nodupB s hnd
  set K := (s.map e).toFinset with hK
  have hmap : (s.map e).Nodup := hnd'.map_on (fun y hy z hz h => heinj y (hlt y hy) z (hlt z hz) h)
  have hKc : K.card = 7 := by rw [hK, List.toFinset_card_of_nodup hmap, List.length_map, hlen]
  have hget : ∀ i, i < 7 → s.getD i 0 ∈ s := fun i hi => getD_mem' (by omega)
  have hec : ec7 T s = K4D9Z.ec7f (has T) s := by
    unfold ec7 K4D9Z.ec7f; rw [List.length_flatMap]
  rw [hec, K4D9B.E9.ec7f_eq] at h
  refine Nat.lt_irrefl 17 (lt_of_lt_of_le h (le_trans ?_ (hsp K hKc)))
  refine Finset.card_le_card_of_injOn (fun p => s(e (s.getD p.1 0), e (s.getD p.2 0))) ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨h1, h2⟩, -, hg⟩ := hp
    have hadj' := (hadj _ (hlt _ (hget _ h1)) _ (hlt _ (hget _ h2))).2 hg
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    refine ⟨hadj', fun v hv => ?_⟩
    rw [Sym2.mem_iff] at hv
    rw [hK, List.mem_toFinset, List.mem_map]
    rcases hv with rfl | rfl
    · exact ⟨_, hget _ h1, rfl⟩
    · exact ⟨_, hget _ h2, rfl⟩
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hp hq
    obtain ⟨⟨hp1, hp2⟩, hplt, -⟩ := hp
    obtain ⟨⟨hq1, hq2⟩, hqlt, -⟩ := hq
    have hidx : ∀ i j, i < 7 → j < 7 → e (s.getD i 0) = e (s.getD j 0) → i = j := by
      intro i j hi hj h
      have h1 := heinj _ (hlt _ (hget i hi)) _ (hlt _ (hget j hj)) h
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)] at h1
      simp only [Option.getD_some] at h1
      exact (List.Nodup.getElem_inj_iff hnd').1 h1
    simp only [Sym2.eq_iff] at hpq
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (hidx _ _ hp1 hq1 h1) (hidx _ _ hp2 hq2 h2)
    · have := hidx _ _ hp1 hq2 h1; have := hidx _ _ hp2 hq1 h2; omega

theorem has_child (n : ℕ) (hn : n < 16) : ∀ (Nb : List ℕ) (P : ℕ), (∀ u ∈ Nb, u < 16) → ∀ x y, x < 16 → y < 16 →
    (has (child n P Nb) x y = true ↔ has P x y = true ∨ (x = n ∧ y ∈ Nb) ∨ (y = n ∧ x ∈ Nb))
  | [], P, _, x, y, _, _ => by simp [child]
  | u :: t, P, hu, x, y, hx, hy => by
    have hu0 : u < 16 := hu u (by simp)
    have ih := has_child n hn t (add P u n) (fun w hw => hu w (List.mem_cons_of_mem _ hw)) x y hx hy
    have e : child n P (u :: t) = child n (add P u n) t := rfl
    rw [e, ih, has_add hu0 hn hx hy]
    simp only [List.mem_cons]
    constructor
    · rintro ((h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> tauto
    · rintro (h | ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩) <;> tauto

/-- add a vertex `v ∉ Q` with label `n` and neighbour labels `Nb` -/
theorem Lab.extend {n : ℕ} {H : SimpleGraph V} {Q : Finset V} {e : ℕ → V} {P : ℕ} (hL : Lab n H Q e P)
    (hn : n < 16) (v : V) (hv : v ∉ Q) (Nb : List ℕ) (hNb : ∀ u ∈ Nb, u < n)
    (hadjv : ∀ i < n, (H.Adj v (e i) ↔ i ∈ Nb)) (hPn : ∀ y < n + 1, has P n y = false ∧ has P y n = false) :
    Lab (n + 1) H (insert v Q) (fun i => if i = n then v else e i) (child n P Nb) := by
  obtain ⟨heQ, heinj, hesurj, hadj⟩ := hL
  have hNb16 : ∀ u ∈ Nb, u < 16 := fun u hu => by have := hNb u hu; omega
  have hnN : n ∉ Nb := fun h => by have := hNb n h; omega
  refine ⟨fun i hi => ?_, fun i hi j hj h => ?_, fun w hw => ?_, fun x hx y hy => ?_⟩
  · by_cases h : i = n
    · simp [h]
    · simp only [h, if_false]; exact Finset.mem_insert_of_mem (heQ i (by omega))
  · by_cases hi' : i = n <;> by_cases hj' : j = n <;> simp only [hi', hj', if_true, if_false] at h
    · omega
    · exact absurd (h ▸ heQ j (by omega)) hv
    · exact absurd (h ▸ heQ i (by omega)) hv
    · exact heinj i (by omega) j (by omega) h
  · rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨n, by omega, by simp⟩
    · obtain ⟨i, hi, rfl⟩ := hesurj w hw
      exact ⟨i, by omega, by simp [show i ≠ n by omega]⟩
  · rw [has_child n hn Nb P hNb16 x y (by omega) (by omega)]
    by_cases hx' : x = n <;> by_cases hy' : y = n
    · simp only [hx', hy', if_true]
      simp [hnN, (hPn n (by omega)).1]
    · simp only [hx', if_true, hy', if_false]
      rw [hadjv y (by omega), (hPn y (by omega)).1]; simp [hy']
    · simp only [hy', if_true, hx', if_false]
      rw [H.adj_comm, hadjv x (by omega), (hPn x (by omega)).2]; simp [hx']
    · simp only [hx', hy', if_false, false_and, or_false]
      exact hadj x (by omega) y (by omega)

end K4D9B.L
end
