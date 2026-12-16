/-
  `CCKP43/Claims44_45.lean`: L1-corrected `IsTransversal`, Claim 4.4 (`claim44_P3`,
  `claim44_part2_forces_adj`, `claim44_triangle`, `claim44_transversal_indep`), and
  Claim 4.5 (`claim45_aux`, `claim45_P3_primes`, `claim45_transversal_no_P3`),
  with Defects L2 and L4b repaired in full.
-/

import CCKP43.PathLemma

namespace CCKP43

open scoped Classical
open SimpleGraph

/-! ### 1. L1-Corrected Transversal Predicate and Shared Cycle-Closing Helpers -/

/-- Valid `x`-transversal (Defect L1 repaired: strictly inside `M \ {xx'}`). -/
def IsTransversal {V : Type*} (G : SimpleGraph V) (M : Finset (Sym2 V))
    (x : V) (W : Finset V) : Prop :=
  (∀ u ∈ W, u ∈ MVerts (M.erase s(x, mate M x)) ∧ G.Adj x u) ∧
  (∀ u ∈ W, ∀ v ∈ W, s(u, mate M u) = s(v, mate M v) → u = v)

def vec4 {α : Type*} (a b c d : α) : ℕ → α
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def vec5 {α : Type*} (a b c d e : α) : ℕ → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

def vec6 {α : Type*} (a b c d e f : α) : ℕ → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

/-- Endpoint selector from an indexed base vertex `base i` and a mate flag `b`. -/
noncomputable def vertOf {V : Type*} (base : ℕ → V) (M : Finset (Sym2 V)) (p : ℕ × Bool) : V :=
  match p.2 with
  | false => base p.1
  | true => mate M (base p.1)

lemma vertOf_edge {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) {base : ℕ → V} {n : ℕ}
    (hbase : ∀ i < n, base i ∈ MVerts M) {p : ℕ × Bool} (hp : p.1 < n) :
    s(vertOf base M p, mate M (vertOf base M p)) = s(base p.1, mate M (base p.1)) := by
  rcases p with ⟨i, b⟩
  cases b
  · rfl
  · dsimp [vertOf]
    rw [mate_mate hM (hbase i hp), Sym2.eq_swap]

lemma vertOf_injOn {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) {base : ℕ → V} {n : ℕ}
    (hbase : ∀ i < n, base i ∈ MVerts M)
    (hedge : ∀ i < n, ∀ j < n, i ≠ j → s(base i, mate M (base i)) ≠ s(base j, mate M (base j)))
    {p q : ℕ × Bool} (hp : p.1 < n) (hq : q.1 < n)
    (heq : vertOf base M p = vertOf base M q) : p = q := by
  by_contra hne
  by_cases hij : p.1 = q.1
  · rcases p with ⟨i, b1⟩
    rcases q with ⟨j, b2⟩
    dsimp at hij
    subst hij
    have hb : b1 ≠ b2 := fun h => hne (by subst h; rfl)
    cases b1 <;> cases b2
    · exact hb rfl
    · exact mate_ne hM (hbase i hp) heq.symm
    · exact mate_ne hM (hbase i hp) heq
    · exact hb rfl
  · have hed := hedge p.1 hp q.1 hq hij
    rw [← vertOf_edge hM hbase hp, ← vertOf_edge hM hbase hq, heq] at hed
    exact hed rfl

lemma vertOf_map_nodup {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) {base : ℕ → V} {n : ℕ}
    (hbase : ∀ i < n, base i ∈ MVerts M)
    (hedge : ∀ i < n, ∀ j < n, i ≠ j → s(base i, mate M (base i)) ≠ s(base j, mate M (base j)))
    {specs : List (ℕ × Bool)} (hnd : specs.Nodup) (hlt : ∀ p ∈ specs, p.1 < n) :
    (specs.map (vertOf base M)).Nodup :=
  hnd.map_on (fun p hp q hq heq => vertOf_injOn hM hbase hedge (hlt p hp) (hlt q hq) heq)

lemma map_ne_nil_of_ne_nil {α β : Type*} (f : α → β) {L : List α} (hL : L ≠ []) :
    L.map f ≠ [] := by
  cases L <;> simp_all

lemma list_map_head {α β : Type*} (f : α → β) {L : List α} (hL : L ≠ []) :
    (L.map f).head (map_ne_nil_of_ne_nil f hL) = f (L.head hL) := by
  cases L with
  | nil => exact absurd rfl hL
  | cons _ _ => rfl

lemma list_map_getLast {α β : Type*} (f : α → β) {L : List α} (hL : L ≠ []) :
    (L.map f).getLast (map_ne_nil_of_ne_nil f hL) = f (L.getLast hL) :=
  List.getLast_map _

/-- Glue a path `P` (from `start` to `r`) with a tagged tail `specs` of distinct edge indices. -/
lemma glue_tagged_tail {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) {start r : V} {P : List V}
    (hP_head : P.head? = some start) (hP_last : P.getLast? = some r)
    (hP_nd : P.Nodup) (hP_ch : P.IsChain G.Adj)
    (hr'_not : mate M r ∉ P)
    {n : ℕ} {base : ℕ → V}
    (hbase : ∀ i < n, base i ∈ MVerts M)
    (hedge : ∀ i < n, ∀ j < n, i ≠ j → s(base i, mate M (base i)) ≠ s(base j, mate M (base j)))
    (specs : List (ℕ × Bool)) (hsp_ne : specs ≠ [])
    (h3 : 3 ≤ P.length + specs.length)
    (hsp_nd : specs.Nodup)
    (hout : ∀ p ∈ specs, p.1 < n ∧
      ((∀ v ∈ P, s(v, mate M v) ≠ s(base p.1, mate M (base p.1))) ∨ (base p.1 = r ∧ p.2 = true)))
    (hQ_ch : (specs.map (vertOf base M)).IsChain G.Adj)
    (hrq : G.Adj r (vertOf base M (specs.head hsp_ne)))
    (hqx : G.Adj (vertOf base M (specs.getLast hsp_ne)) start) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = P.length + specs.length := by
  let Q := specs.map (vertOf base M)
  have hQ_ne : Q ≠ [] := map_ne_nil_of_ne_nil _ hsp_ne
  have hQ_nd : Q.Nodup := vertOf_map_nodup hM hbase hedge hsp_nd (fun p hp => (hout p hp).1)
  have hdisj : ∀ q ∈ Q, q ∉ P := by
    intro q hq hqP
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    obtain ⟨hp_lt, hcases⟩ := hout p hp
    rcases hcases with hnot | ⟨hbr, hbt⟩
    · exact hnot _ hqP (vertOf_edge hM hbase hp_lt)
    · rcases p with ⟨i, b⟩
      dsimp at hbr hbt
      subst hbt
      dsimp [vertOf] at hqP
      rw [hbr] at hqP
      exact hr'_not hqP
  have hlen : 3 ≤ P.length + Q.length := by simpa [Q] using h3
  have hrq' : G.Adj r (Q.head hQ_ne) := by simpa [Q, list_map_head] using hrq
  have hqx' : G.Adj (Q.getLast hQ_ne) start := by simpa [Q, list_map_getLast] using hqx
  obtain ⟨u, p, hp, hplen⟩ :=
    glue_path_cycle P Q hlen hP_head hP_last hP_nd hP_ch hQ_ne hQ_nd hQ_ch hdisj hrq' hqx'
  exact ⟨u, p, hp, by simpa [Q] using hplen⟩

/-- Close a 6-cycle from tagged edge indices. -/
lemma cycle6_tagged {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) {n : ℕ} {base : ℕ → V}
    (hbase : ∀ i < n, base i ∈ MVerts M)
    (hedge : ∀ i < n, ∀ j < n, i ≠ j → s(base i, mate M (base i)) ≠ s(base j, mate M (base j)))
    (specs : List (ℕ × Bool)) (hsp_ne : specs ≠ [])
    (hlen : specs.length = 6) (hsp_nd : specs.Nodup) (hlt : ∀ p ∈ specs, p.1 < n)
    (hch : (specs.map (vertOf base M)).IsChain G.Adj)
    (hclose : G.Adj (vertOf base M (specs.getLast hsp_ne)) (vertOf base M (specs.head hsp_ne))) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6 := by
  let L := specs.map (vertOf base M)
  have hL_ne : L ≠ [] := map_ne_nil_of_ne_nil _ hsp_ne
  have hL_len : L.length = 6 := by simp [L, hlen]
  have hL_nd : L.Nodup := vertOf_map_nodup hM hbase hedge hsp_nd hlt
  have hclose' : G.Adj (L.getLast hL_ne) (L.head hL_ne) := by
    simpa [L, list_map_getLast, list_map_head] using hclose
  obtain ⟨u, p, hp, hplen⟩ := list_to_isCycle L (by omega) hL_nd hch hclose'
  exact ⟨u, p, hp, by omega⟩

lemma mem_MVerts_of_sym2_mem {V : Type*} {M : Finset (Sym2 V)} {u v : V}
    (h : s(u, v) ∈ M) : u ∈ MVerts M :=
  mem_MVerts_iff.mpr ⟨_, h, Sym2.mem_mk_left _ _⟩

lemma mem_MVerts_of_mem_subset {V : Type*} {M M' : Finset (Sym2 V)} (hsub : M' ⊆ M) {v : V}
    (hv : v ∈ MVerts M') : v ∈ MVerts M := by
  obtain ⟨e, he, hve⟩ := mem_MVerts_iff.mp hv
  exact mem_MVerts_iff.mpr ⟨e, hsub he, hve⟩

lemma edge_ne_of_mem_MVerts_erase {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) {x y : V} (hx : x ∈ MVerts M)
    (hy : y ∈ MVerts (M.erase s(x, mate M x))) :
    s(x, mate M x) ≠ s(y, mate M y) := by
  obtain ⟨hy_mv, hyx, hyx'⟩ := (mem_MVerts_erase_iff hM hx).mp hy
  rw [ne_eq, same_edge_iff hM hx hy_mv]
  rintro (rfl | h)
  · exact hyx rfl
  · exact hyx' (by rw [h, mate_mate hM hy_mv])

lemma edge4_inj {V : Type*} {M : Finset (Sym2 V)} {v0 v1 v2 v3 : V}
    (h01 : s(v0, mate M v0) ≠ s(v1, mate M v1)) (h02 : s(v0, mate M v0) ≠ s(v2, mate M v2))
    (h03 : s(v0, mate M v0) ≠ s(v3, mate M v3)) (h12 : s(v1, mate M v1) ≠ s(v2, mate M v2))
    (h13 : s(v1, mate M v1) ≠ s(v3, mate M v3)) (h23 : s(v2, mate M v2) ≠ s(v3, mate M v3)) :
    ∀ i < 4, ∀ j < 4, i ≠ j →
      s(vec4 v0 v1 v2 v3 i, mate M (vec4 v0 v1 v2 v3 i)) ≠
      s(vec4 v0 v1 v2 v3 j, mate M (vec4 v0 v1 v2 v3 j)) := by
  intro i hi j hj hne
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hne | exact h01 | exact h02 | exact h03
    | exact h01.symm | exact h12 | exact h13
    | exact h02.symm | exact h12.symm | exact h23
    | exact h03.symm | exact h13.symm | exact h23.symm

lemma edge5_base_inj {V : Type*} {M : Finset (Sym2 V)} {v0 v1 v2 v3 v4 : V}
    (h01 : s(v0, mate M v0) ≠ s(v1, mate M v1)) (h02 : s(v0, mate M v0) ≠ s(v2, mate M v2))
    (h03 : s(v0, mate M v0) ≠ s(v3, mate M v3)) (h04 : s(v0, mate M v0) ≠ s(v4, mate M v4))
    (h12 : s(v1, mate M v1) ≠ s(v2, mate M v2)) (h13 : s(v1, mate M v1) ≠ s(v3, mate M v3))
    (h14 : s(v1, mate M v1) ≠ s(v4, mate M v4)) (h23 : s(v2, mate M v2) ≠ s(v3, mate M v3))
    (h24 : s(v2, mate M v2) ≠ s(v4, mate M v4)) (h34 : s(v3, mate M v3) ≠ s(v4, mate M v4)) :
    ∀ i < 5, ∀ j < 5, i ≠ j →
      s(vec5 v0 v1 v2 v3 v4 i, mate M (vec5 v0 v1 v2 v3 v4 i)) ≠
      s(vec5 v0 v1 v2 v3 v4 j, mate M (vec5 v0 v1 v2 v3 v4 j)) := by
  intro i hi j hj hne
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hne | exact h01 | exact h02 | exact h03 | exact h04
    | exact h01.symm | exact h12 | exact h13 | exact h14
    | exact h02.symm | exact h12.symm | exact h23 | exact h24
    | exact h03.symm | exact h13.symm | exact h23.symm | exact h34
    | exact h04.symm | exact h14.symm | exact h24.symm | exact h34.symm

lemma edge6_inj {V : Type*} {M : Finset (Sym2 V)} {v0 v1 v2 v3 v4 v5 : V}
    (h01 : s(v0, mate M v0) ≠ s(v1, mate M v1)) (h02 : s(v0, mate M v0) ≠ s(v2, mate M v2))
    (h03 : s(v0, mate M v0) ≠ s(v3, mate M v3)) (h04 : s(v0, mate M v0) ≠ s(v4, mate M v4))
    (h05 : s(v0, mate M v0) ≠ s(v5, mate M v5))
    (h12 : s(v1, mate M v1) ≠ s(v2, mate M v2)) (h13 : s(v1, mate M v1) ≠ s(v3, mate M v3))
    (h14 : s(v1, mate M v1) ≠ s(v4, mate M v4)) (h15 : s(v1, mate M v1) ≠ s(v5, mate M v5))
    (h23 : s(v2, mate M v2) ≠ s(v3, mate M v3)) (h24 : s(v2, mate M v2) ≠ s(v4, mate M v4))
    (h25 : s(v2, mate M v2) ≠ s(v5, mate M v5))
    (h34 : s(v3, mate M v3) ≠ s(v4, mate M v4)) (h35 : s(v3, mate M v3) ≠ s(v5, mate M v5))
    (h45 : s(v4, mate M v4) ≠ s(v5, mate M v5)) :
    ∀ i < 6, ∀ j < 6, i ≠ j →
      s(vec6 v0 v1 v2 v3 v4 v5 i, mate M (vec6 v0 v1 v2 v3 v4 v5 i)) ≠
      s(vec6 v0 v1 v2 v3 v4 v5 j, mate M (vec6 v0 v1 v2 v3 v4 v5 j)) := by
  intro i hi j hj hne
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hne | exact h01 | exact h02 | exact h03 | exact h04 | exact h05
    | exact h01.symm | exact h12 | exact h13 | exact h14 | exact h15
    | exact h02.symm | exact h12.symm | exact h23 | exact h24 | exact h25
    | exact h03.symm | exact h13.symm | exact h23.symm | exact h34 | exact h35
    | exact h04.symm | exact h14.symm | exact h24.symm | exact h34.symm | exact h45
    | exact h05.symm | exact h15.symm | exact h25.symm | exact h35.symm | exact h45.symm

/-! ### 2. Claim 4.4(a): 4-Edge Fan with a `P_3` (`claim44_P3`, Step 9) -/

private lemma claim44_P3_branch2 {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    {x y z w : V}
    (hx : x ∈ MVerts M) (hy : y ∈ MVerts M) (hz : z ∈ MVerts M) (hw : w ∈ MVerts M)
    (hxy_e : s(x, mate M x) ≠ s(y, mate M y))
    (hxz_e : s(x, mate M x) ≠ s(z, mate M z))
    (hxw_e : s(x, mate M x) ≠ s(w, mate M w))
    (hyz_e : s(y, mate M y) ≠ s(z, mate M z))
    (hyw_e : s(y, mate M y) ≠ s(w, mate M w))
    (hzw_e : s(z, mate M z) ≠ s(w, mate M w))
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hxw : G.Adj x w) (hyz : G.Adj y z) (hzw : G.Adj z w)
    (hcard' : (((M.erase s(x, mate M x)).erase s(y, mate M y)).erase s(z, mate M z)).card = 3)
    (hsp : IsXSpecial G (((M.erase s(x, mate M x)).erase s(y, mate M y)).erase s(z, mate M z)) w) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6 := by
  let M' := ((M.erase s(x, mate M x)).erase s(y, mate M y)).erase s(z, mate M z)
  have hsub : M' ⊆ M := (Finset.erase_subset _ _).trans
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hM' : IsMatchingSet G M' := hM.subset hsub
  have hA : 1 < (specialA G M' w).card := by rw [specialA_card hM' hsp, hcard']; omega
  obtain ⟨s, hs, r, hr, hsr⟩ := Finset.one_lt_card.mp hA
  have hs_er := (Finset.mem_filter.mp hs).1
  have hr_er := (Finset.mem_filter.mp hr).1
  have hs_er_M := ((mem_MVerts_erase_iff hM' hsp.mem).mp hs_er).1
  have hr_er_M := ((mem_MVerts_erase_iff hM' hsp.mem).mp hr_er).1
  have hs_mv : s ∈ MVerts M := mem_MVerts_of_mem_subset hsub hs_er_M
  have hr_mv : r ∈ MVerts M := mem_MVerts_of_mem_subset hsub hr_er_M
  have hms : mate M' s = mate M s := mate_of_subset hM hsub hs_er_M
  have hmr : mate M' r = mate M r := mate_of_subset hM hsub hr_er_M
  have hws : G.Adj w s := (Finset.mem_filter.mp hs).2
  have hwr : G.Adj w r := (Finset.mem_filter.mp hr).2
  have hsr' : G.Adj (mate M s) (mate M r) := by
    rw [← hms, ← hmr]; exact hsp.b_clique s hs r hr hsr
  have h_not3 : ∀ v ∈ MVerts M',
      s(v, mate M v) ≠ s(x, mate M x) ∧ s(v, mate M v) ≠ s(y, mate M y) ∧
      s(v, mate M v) ≠ s(z, mate M z) := by
    intro v hv
    have hm : s(v, mate M v) ∈ M' := by
      rw [← mate_of_subset hM hsub hv]; exact mate_spec hv
    simp only [M', Finset.mem_erase] at hm
    exact ⟨hm.2.2.1, hm.2.1, hm.1⟩
  have hxs_e : s(x, mate M x) ≠ s(s, mate M s) := (h_not3 s hs_er_M).1.symm
  have hys_e : s(y, mate M y) ≠ s(s, mate M s) := (h_not3 s hs_er_M).2.1.symm
  have hzs_e : s(z, mate M z) ≠ s(s, mate M s) := (h_not3 s hs_er_M).2.2.symm
  have hxr_e : s(x, mate M x) ≠ s(r, mate M r) := (h_not3 r hr_er_M).1.symm
  have hyr_e : s(y, mate M y) ≠ s(r, mate M r) := (h_not3 r hr_er_M).2.1.symm
  have hzr_e : s(z, mate M z) ≠ s(r, mate M r) := (h_not3 r hr_er_M).2.2.symm
  have hws_e : s(w, mate M w) ≠ s(s, mate M s) := by
    rw [← mate_of_subset hM hsub hsp.mem, ← hms]
    have hm := (mem_MVerts_erase_iff hM' hsp.mem).mp hs_er
    rw [ne_eq, same_edge_iff hM' hsp.mem hm.1]
    rintro (h | h)
    · exact hm.2.1 h.symm
    · exact hm.2.2 (by rw [h, mate_mate hM' hs_er_M])
  have hwr_e : s(w, mate M w) ≠ s(r, mate M r) := by
    rw [← mate_of_subset hM hsub hsp.mem, ← hmr]
    have hm := (mem_MVerts_erase_iff hM' hsp.mem).mp hr_er
    rw [ne_eq, same_edge_iff hM' hsp.mem hm.1]
    rintro (h | h)
    · exact hm.2.1 h.symm
    · exact hm.2.2 (by rw [h, mate_mate hM' hr_er_M])
  have hsr_e : s(s, mate M s) ≠ s(r, mate M r) := by
    rw [← hms, ← hmr, ne_eq, same_edge_iff hM' hs_er_M hr_er_M]
    rintro (h | h)
    · exact hsr h
    · exact (specialA_disjoint_mates hM' hsp).1 s hs r hr h
  let base := vec6 x y z w s r
  have hbase : ∀ i < 6, base i ∈ MVerts M := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [base, vec6] <;> assumption
  have hedge := edge6_inj hxy_e hxz_e hxw_e hxs_e hxr_e hyz_e hyw_e hys_e hyr_e
    hzw_e hzs_e hzr_e hws_e hwr_e hsr_e
  rcases strongAdj_matching_edges hM hS hx hr_mv hxr_e with hrx | hrx' | hx'r | hx'r'
  · refine cycle6_tagged hM hbase hedge [(0, false), (5, false), (5, true), (4, true), (4, false), (3, false)]
      (List.cons_ne_nil _ _) rfl (by simp) (by simp) ?_ hxw.symm
    exact List.isChain_cons_cons.mpr ⟨hrx, List.isChain_cons_cons.mpr ⟨mate_adj hM hr_mv,
      List.isChain_cons_cons.mpr ⟨hsr'.symm, List.isChain_cons_cons.mpr ⟨(mate_adj hM hs_mv).symm,
      List.isChain_cons_cons.mpr ⟨hws.symm, .singleton _⟩⟩⟩⟩⟩
  · refine cycle6_tagged hM hbase hedge [(0, false), (5, true), (4, true), (4, false), (3, false), (2, false)]
      (List.cons_ne_nil _ _) rfl (by simp) (by simp) ?_ hxz.symm
    exact List.isChain_cons_cons.mpr ⟨hrx', List.isChain_cons_cons.mpr ⟨hsr'.symm,
      List.isChain_cons_cons.mpr ⟨(mate_adj hM hs_mv).symm, List.isChain_cons_cons.mpr ⟨hws.symm,
      List.isChain_cons_cons.mpr ⟨hzw.symm, .singleton _⟩⟩⟩⟩⟩
  · refine cycle6_tagged hM hbase hedge [(0, false), (0, true), (5, false), (3, false), (2, false), (1, false)]
      (List.cons_ne_nil _ _) rfl (by simp) (by simp) ?_ hxy.symm
    exact List.isChain_cons_cons.mpr ⟨mate_adj hM hx, List.isChain_cons_cons.mpr ⟨hx'r,
      List.isChain_cons_cons.mpr ⟨hwr.symm, List.isChain_cons_cons.mpr ⟨hzw.symm,
      List.isChain_cons_cons.mpr ⟨hyz.symm, .singleton _⟩⟩⟩⟩⟩
  · refine cycle6_tagged hM hbase hedge [(0, false), (0, true), (5, true), (4, true), (4, false), (3, false)]
      (List.cons_ne_nil _ _) rfl (by simp) (by simp) ?_ hxw.symm
    exact List.isChain_cons_cons.mpr ⟨mate_adj hM hx, List.isChain_cons_cons.mpr ⟨hx'r',
      List.isChain_cons_cons.mpr ⟨hsr'.symm, List.isChain_cons_cons.mpr ⟨(mate_adj hM hs_mv).symm,
      List.isChain_cons_cons.mpr ⟨hws.symm, .singleton _⟩⟩⟩⟩⟩

/-- Lemma 9.1 (Claim 4.4(a)): a 4-edge fan `(x; y, z, w)` with `yz, zw ∈ E(G)` yields `C_{2k}`. -/
theorem claim44_P3 {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
    (hk : 3 ≤ k) (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hcard : M.card = 2 * k)
    {x y z w : V}
    (hx : x ∈ MVerts M) (hy : y ∈ MVerts M) (hz : z ∈ MVerts M) (hw : w ∈ MVerts M)
    (hxy_e : s(x, mate M x) ≠ s(y, mate M y))
    (hxz_e : s(x, mate M x) ≠ s(z, mate M z))
    (hxw_e : s(x, mate M x) ≠ s(w, mate M w))
    (hyz_e : s(y, mate M y) ≠ s(z, mate M z))
    (hyw_e : s(y, mate M y) ≠ s(w, mate M w))
    (hzw_e : s(z, mate M z) ≠ s(w, mate M w))
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hxw : G.Adj x w)
    (hyz : G.Adj y z) (hzw : G.Adj z w) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k := by
  let M1 := M.erase s(x, mate M x)
  let M2 := M1.erase s(y, mate M y)
  let M' := M2.erase s(z, mate M z)
  have hsub : M' ⊆ M := (Finset.erase_subset _ _).trans
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hM' : IsMatchingSet G M' := hM.subset hsub
  have hS' : IsStrongCliqueSet G M' := hS.subset hsub
  have hy_in1 : s(y, mate M y) ∈ M1 := Finset.mem_erase.mpr ⟨hxy_e.symm, mate_spec hy⟩
  have hz_in2 : s(z, mate M z) ∈ M2 :=
    Finset.mem_erase.mpr ⟨hyz_e.symm, Finset.mem_erase.mpr ⟨hxz_e.symm, mate_spec hz⟩⟩
  have hw_in3 : s(w, mate M w) ∈ M' :=
    Finset.mem_erase.mpr ⟨hzw_e.symm, Finset.mem_erase.mpr ⟨hyw_e.symm,
      Finset.mem_erase.mpr ⟨hxw_e.symm, mate_spec hw⟩⟩⟩
  have hcard' : M'.card = 2 * k - 3 := by
    have h1 : M1.card = M.card - 1 := Finset.card_erase_of_mem (mate_spec hx)
    have h2 : M2.card = M1.card - 1 := Finset.card_erase_of_mem hy_in1
    have h3 : M'.card = M2.card - 1 := Finset.card_erase_of_mem hz_in2
    omega
  have hw' : w ∈ MVerts M' := mem_MVerts_of_sym2_mem hw_in3
  by_cases hex : ∃ r P, IsXMPath G M' w r (2 * k - 4) P
  · obtain ⟨r, P, hP⟩ := hex
    have hr' : r ∈ MVerts M' := hP.verts_sub r hP.last_mem
    have hmr_eq : mate M' r = mate M r := mate_of_subset hM hsub hr'
    have hr_mv : r ∈ MVerts M := mem_MVerts_of_mem_subset hsub hr'
    have hr'_not : mate M r ∉ P := hmr_eq ▸ hP.end_mate_not_mem hM'
    have hP_edge_M' : ∀ v ∈ P, s(v, mate M v) ∈ M' := fun v hv => by
      have hv' := hP.verts_sub v hv
      rw [← mate_of_subset hM hsub hv']
      exact mate_spec hv'
    have hr_mem_M' : s(r, mate M r) ∈ M' := hP_edge_M' r hP.last_mem
    have hxr_e : s(x, mate M x) ≠ s(r, mate M r) := fun h =>
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr_mem_M'))).1 h.symm
    have hyr_e : s(y, mate M y) ≠ s(r, mate M r) := fun h =>
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr_mem_M')).1 h.symm
    have hzr_e : s(z, mate M z) ≠ s(r, mate M r) := fun h =>
      (Finset.mem_erase.mp hr_mem_M').1 h.symm
    let base := vec4 x y z r
    have hbase : ∀ i < 4, base i ∈ MVerts M := by
      intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        dsimp [base, vec4] <;> assumption
    have hedge := edge4_inj hxy_e hxz_e hxr_e hyz_e hyr_e hzr_e
    have hout : ∀ p ∈ [(0, false), (0, true), (1, false), (2, false), (3, true)],
        p.1 < 4 ∧ ((∀ v ∈ P, s(v, mate M v) ≠ s(base p.1, mate M (base p.1))) ∨
          (base p.1 = r ∧ p.2 = true)) := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · refine ⟨by omega, Or.inl fun v hv heq => ?_⟩
        have hm := hP_edge_M' v hv
        rw [heq] at hm
        exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))).1 rfl
      · refine ⟨by omega, Or.inl fun v hv heq => ?_⟩
        have hm := hP_edge_M' v hv
        rw [heq] at hm
        exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))).1 rfl
      · refine ⟨by omega, Or.inl fun v hv heq => ?_⟩
        have hm := hP_edge_M' v hv
        rw [heq] at hm
        exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1 rfl
      · refine ⟨by omega, Or.inl fun v hv heq => ?_⟩
        have hm := hP_edge_M' v hv
        rw [heq] at hm
        exact (Finset.mem_erase.mp hm).1 rfl
      · exact ⟨by omega, Or.inr ⟨rfl, rfl⟩⟩
    have hP_len : P.length = 2 * k - 3 := by have := hP.length_eq; omega
    rcases strongAdj_matching_edges hM hS hr_mv hx hxr_e.symm with hrx | hrx' | hr'x | hr'x'
    · obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP.head_eq hP.last_eq hP.nodup hP.chain hr'_not
        hbase hedge [(0, false), (1, false), (2, false)] (List.cons_ne_nil _ _)
        (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp)
        (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl <;> simp))
        (List.isChain_cons_cons.mpr ⟨by exact hxy,
          List.isChain_cons_cons.mpr ⟨by exact hyz, .singleton _⟩⟩)
        (by exact hrx) (by exact hzw)
      exact ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩
    · obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP.head_eq hP.last_eq hP.nodup hP.chain hr'_not
        hbase hedge [(0, true), (0, false), (2, false)] (List.cons_ne_nil _ _)
        (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp)
        (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl <;> simp))
        (List.isChain_cons_cons.mpr ⟨by exact (mate_adj hM hx).symm,
          List.isChain_cons_cons.mpr ⟨by exact hxz, .singleton _⟩⟩)
        (by exact hrx') (by exact hzw)
      exact ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩
    · obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP.head_eq hP.last_eq hP.nodup hP.chain hr'_not
        hbase hedge [(3, true), (0, false), (2, false)] (List.cons_ne_nil _ _)
        (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp)
        (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl <;> simp))
        (List.isChain_cons_cons.mpr ⟨by exact hr'x,
          List.isChain_cons_cons.mpr ⟨by exact hxz, .singleton _⟩⟩)
        (by exact mate_adj hM hr_mv) (by exact hzw)
      exact ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩
    · obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP.head_eq hP.last_eq hP.nodup hP.chain hr'_not
        hbase hedge [(3, true), (0, true), (0, false)] (List.cons_ne_nil _ _)
        (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp)
        (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl <;> simp))
        (List.isChain_cons_cons.mpr ⟨by exact hr'x',
          List.isChain_cons_cons.mpr ⟨by exact (mate_adj hM hx).symm, .singleton _⟩⟩)
        (by exact mate_adj hM hr_mv) (by exact hxw)
      exact ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩
  · have hdich := xmPath_failure_cases hM' hS' (by omega) hw' (by omega) (by omega) hex
    rcases hdich with ⟨hL1, _⟩ | ⟨hL2, hsp⟩ | ⟨hL3, _⟩
    · omega
    · have hk3 : k = 3 := by omega
      subst hk3
      have hcard3 : M'.card = 3 := by omega
      simpa using claim44_P3_branch2 hM hS hx hy hz hw hxy_e hxz_e hxw_e hyz_e hyw_e hzw_e
        hxy hxz hxw hyz hzw hcard3 hsp
    · omega

/-! ### 3. Claim 4.4(b): 3-Edge Triangle & Universal Corollary 4.4 (Step 10, L2 & L4b Repaired) -/

/-- Sub-step 10.1 (Repair L4b): symmetric edge-forcing helper `G.Adj r a`. -/
private lemma claim44_part2_forces_adj {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    {k : ℕ} (hk : 3 ≤ k) (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    {a b z r : V}
    (ha : a ∈ MVerts M) (hb : b ∈ MVerts M) (hz : z ∈ MVerts M) (hr : r ∈ MVerts M)
    (hab_e : s(a, mate M a) ≠ s(b, mate M b))
    (haz_e : s(a, mate M a) ≠ s(z, mate M z))
    (har_e : s(a, mate M a) ≠ s(r, mate M r))
    (hbz_e : s(b, mate M b) ≠ s(z, mate M z))
    (hbr_e : s(b, mate M b) ≠ s(r, mate M r))
    (hzr_e : s(z, mate M z) ≠ s(r, mate M r))
    (hab : G.Adj a b) (haz : G.Adj a z) (hbz : G.Adj b z)
    {P : List V} (hP_len : P.length = 2 * k - 3)
    (hP_head : P.head? = some z) (hP_last : P.getLast? = some r)
    (hP_nd : P.Nodup) (hP_ch : P.IsChain G.Adj)
    (hP_disj : ∀ v ∈ P, s(v, mate M v) ≠ s(a, mate M a) ∧ s(v, mate M v) ≠ s(b, mate M b))
    (hr'_not : mate M r ∉ P) :
    G.Adj r a := by
  let base := vec4 a b z r
  have hbase : ∀ i < 4, base i ∈ MVerts M := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      dsimp [base, vec4] <;> assumption
  have hedge := edge4_inj hab_e haz_e har_e hbz_e hbr_e hzr_e
  have hout : ∀ p ∈ [(0, false), (0, true), (1, false), (3, true)],
      p.1 < 4 ∧ ((∀ v ∈ P, s(v, mate M v) ≠ s(base p.1, mate M (base p.1))) ∨
        (base p.1 = r ∧ p.2 = true)) := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by omega, Or.inl fun v hv heq => (hP_disj v hv).1 heq⟩
    · exact ⟨by omega, Or.inl fun v hv heq => (hP_disj v hv).1 heq⟩
    · exact ⟨by omega, Or.inl fun v hv heq => (hP_disj v hv).2 heq⟩
    · exact ⟨by omega, Or.inr ⟨rfl, rfl⟩⟩
  rcases strongAdj_matching_edges hM hS hr ha har_e.symm with hra | hra' | hr'a | hr'a'
  · exact hra
  · exfalso
    obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP_head hP_last hP_nd hP_ch hr'_not
      hbase hedge [(0, true), (0, false), (1, false)] (List.cons_ne_nil _ _)
      (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp) (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl <;> simp))
      (List.isChain_cons_cons.mpr ⟨by exact (mate_adj hM ha).symm,
        List.isChain_cons_cons.mpr ⟨by exact hab, .singleton _⟩⟩)
      (by exact hra') (by exact hbz)
    exact hC2k ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩
  · exfalso
    obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP_head hP_last hP_nd hP_ch hr'_not
      hbase hedge [(3, true), (0, false), (1, false)] (List.cons_ne_nil _ _)
      (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp) (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl <;> simp))
      (List.isChain_cons_cons.mpr ⟨by exact hr'a,
        List.isChain_cons_cons.mpr ⟨by exact hab, .singleton _⟩⟩)
      (by exact mate_adj hM hr) (by exact hbz)
    exact hC2k ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩
  · exfalso
    obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP_head hP_last hP_nd hP_ch hr'_not
      hbase hedge [(3, true), (0, true), (0, false)] (List.cons_ne_nil _ _)
      (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp) (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl <;> simp))
      (List.isChain_cons_cons.mpr ⟨by exact hr'a',
        List.isChain_cons_cons.mpr ⟨by exact (mate_adj hM ha).symm, .singleton _⟩⟩)
      (by exact mate_adj hM hr) (by exact haz)
    exact hC2k ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩

/-- Lemma 10.2 (Claim 4.4(b)): a triangle `(x, y, z)` on 3 distinct edges of `M` yields `C_{2k}`. -/
theorem claim44_triangle {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
    (hk : 3 ≤ k) (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hcard : M.card = 2 * k)
    {x y z : V}
    (hx : x ∈ MVerts M) (hy : y ∈ MVerts M) (hz : z ∈ MVerts M)
    (hxy_e : s(x, mate M x) ≠ s(y, mate M y))
    (hxz_e : s(x, mate M x) ≠ s(z, mate M z))
    (hyz_e : s(y, mate M y) ≠ s(z, mate M z))
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k := by
  by_contra hC2k
  let M1 := M.erase s(x, mate M x)
  let M' := M1.erase s(y, mate M y)
  have hsub : M' ⊆ M := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hM' : IsMatchingSet G M' := hM.subset hsub
  have hS' : IsStrongCliqueSet G M' := hS.subset hsub
  have hy_in1 : s(y, mate M y) ∈ M1 := Finset.mem_erase.mpr ⟨hxy_e.symm, mate_spec hy⟩
  have hz_in2 : s(z, mate M z) ∈ M' :=
    Finset.mem_erase.mpr ⟨hyz_e.symm, Finset.mem_erase.mpr ⟨hxz_e.symm, mate_spec hz⟩⟩
  have hcard' : M'.card = 2 * k - 2 := by
    have h1 : M1.card = M.card - 1 := Finset.card_erase_of_mem (mate_spec hx)
    have h2 : M'.card = M1.card - 1 := Finset.card_erase_of_mem hy_in1
    omega
  have hz' : z ∈ MVerts M' := mem_MVerts_of_sym2_mem hz_in2
  by_cases hex : ∃ r P, IsXMPath G M' z r (2 * k - 4) P
  · obtain ⟨r, P, hP⟩ := hex
    have hr' : r ∈ MVerts M' := hP.verts_sub r hP.last_mem
    have hmr_eq : mate M' r = mate M r := mate_of_subset hM hsub hr'
    have hmz_eq : mate M' z = mate M z := mate_of_subset hM hsub hz'
    have hr_mv : r ∈ MVerts M := mem_MVerts_of_mem_subset hsub hr'
    have hr'_not : mate M r ∉ P := hmr_eq ▸ hP.end_mate_not_mem hM'
    have hP_edge_M' : ∀ v ∈ P, s(v, mate M v) ∈ M' := fun v hv => by
      have hv' := hP.verts_sub v hv
      rw [← mate_of_subset hM hsub hv']
      exact mate_spec hv'
    have hP_disj : ∀ v ∈ P, s(v, mate M v) ≠ s(x, mate M x) ∧ s(v, mate M v) ≠ s(y, mate M y) := by
      intro v hv
      have hm := hP_edge_M' v hv
      simp only [M', M1, Finset.mem_erase] at hm
      exact ⟨hm.2.1, hm.1⟩
    have hxr_e : s(x, mate M x) ≠ s(r, mate M r) := (hP_disj r hP.last_mem).1.symm
    have hyr_e : s(y, mate M y) ≠ s(r, mate M r) := (hP_disj r hP.last_mem).2.symm
    have hzr_e : s(z, mate M z) ≠ s(r, mate M r) := by
      rw [← hmz_eq, ← hmr_eq]
      exact (hP.end_edge_ne_start_edge hM').symm
    have hP_len : P.length = 2 * k - 3 := by have := hP.length_eq; omega
    have hrx := claim44_part2_forces_adj hk hM hS hC2k hx hy hz hr_mv hxy_e hxz_e hxr_e hyz_e hyr_e hzr_e
      hxy hxz hyz hP_len hP.head_eq hP.last_eq hP.nodup hP.chain hP_disj hr'_not
    have hP_disj' : ∀ v ∈ P, s(v, mate M v) ≠ s(y, mate M y) ∧ s(v, mate M v) ≠ s(x, mate M x) :=
      fun v hv => ⟨(hP_disj v hv).2, (hP_disj v hv).1⟩
    have hry := claim44_part2_forces_adj hk hM hS hC2k hy hx hz hr_mv hxy_e.symm hyz_e hyr_e hxz_e hxr_e hzr_e
      hxy.symm hyz hxz hP_len hP.head_eq hP.last_eq hP.nodup hP.chain hP_disj' hr'_not
    exact hC2k (claim44_P3 hk hM hS hcard hx hr_mv hy hz hxr_e hxy_e hxz_e hyr_e.symm hzr_e.symm hyz_e
      hrx.symm hxy hxz hry hyz)
  · have hdich := xmPath_failure_cases hM' hS' (by omega) hz' (by omega) (by omega) hex
    rcases hdich with ⟨hL1, _⟩ | ⟨hL2, hsp⟩ | ⟨hL3, _⟩
    · omega
    · have hk3 : k = 3 := by omega
      subst hk3
      exact hC2k (special_card4_has_C6 hM' (by omega) hsp)
    · omega

/-- Corollary 10.3 (Universal Claim 4.4, Defect L2 fixed): for every `x` and every valid
    `x`-transversal `W`, if `W` is not independent, `G` contains a `C_{2k}`. -/
theorem claim44_transversal_indep {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
    (hk : 3 ≤ k) (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hcard : M.card = 2 * k)
    {x : V} (hx : x ∈ MVerts M) {W : Finset V} (hW : IsTransversal G M x W)
    (hdep : ∃ y ∈ W, ∃ z ∈ W, G.Adj y z) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k := by
  obtain ⟨y, hy, z, hz, hyz⟩ := hdep
  have hyz_ne : y ≠ z := G.ne_of_adj hyz
  have hy_mv : y ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp (hW.1 y hy).1).1
  have hz_mv : z ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp (hW.1 z hz).1).1
  have hxy_e : s(x, mate M x) ≠ s(y, mate M y) := edge_ne_of_mem_MVerts_erase hM hx (hW.1 y hy).1
  have hxz_e : s(x, mate M x) ≠ s(z, mate M z) := edge_ne_of_mem_MVerts_erase hM hx (hW.1 z hz).1
  have hyz_e : s(y, mate M y) ≠ s(z, mate M z) := fun h => hyz_ne (hW.2 y hy z hz h)
  exact claim44_triangle hk hM hS hcard hx hy_mv hz_mv hxy_e hxz_e hyz_e
    (hW.1 y hy).2 (hW.1 z hz).2 hyz

/-! ### 4. Claim 4.5: 4-Edge Fan with a Mate-`P_3` & Universal Corollary 4.5 (Step 11) -/

/-- Sub-step 11.1: oriented auxiliary lemma for `4 ≤ k` (`G.Adj y (mate M w)`). -/
lemma claim45_aux {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
    (hk4 : 4 ≤ k) (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hcard : M.card = 2 * k)
    {x y z w : V}
    (hx : x ∈ MVerts M) (hy : y ∈ MVerts M) (hz : z ∈ MVerts M) (hw : w ∈ MVerts M)
    (hxy_e : s(x, mate M x) ≠ s(y, mate M y))
    (hxz_e : s(x, mate M x) ≠ s(z, mate M z))
    (hxw_e : s(x, mate M x) ≠ s(w, mate M w))
    (hyz_e : s(y, mate M y) ≠ s(z, mate M z))
    (hyw_e : s(y, mate M y) ≠ s(w, mate M w))
    (hzw_e : s(z, mate M z) ≠ s(w, mate M w))
    (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hyz' : G.Adj (mate M y) (mate M z)) (hzw' : G.Adj (mate M z) (mate M w))
    (hyw' : G.Adj y (mate M w)) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k := by
  let M1 := M.erase s(x, mate M x)
  let M2 := M1.erase s(y, mate M y)
  let M' := M2.erase s(z, mate M z)
  have hsub : M' ⊆ M := (Finset.erase_subset _ _).trans
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hM' : IsMatchingSet G M' := hM.subset hsub
  have hS' : IsStrongCliqueSet G M' := hS.subset hsub
  have hy_in1 : s(y, mate M y) ∈ M1 := Finset.mem_erase.mpr ⟨hxy_e.symm, mate_spec hy⟩
  have hz_in2 : s(z, mate M z) ∈ M2 :=
    Finset.mem_erase.mpr ⟨hyz_e.symm, Finset.mem_erase.mpr ⟨hxz_e.symm, mate_spec hz⟩⟩
  have hw_in3 : s(w, mate M w) ∈ M' :=
    Finset.mem_erase.mpr ⟨hzw_e.symm, Finset.mem_erase.mpr ⟨hyw_e.symm,
      Finset.mem_erase.mpr ⟨hxw_e.symm, mate_spec hw⟩⟩⟩
  have hcard' : M'.card = 2 * k - 3 := by
    have h1 : M1.card = M.card - 1 := Finset.card_erase_of_mem (mate_spec hx)
    have h2 : M2.card = M1.card - 1 := Finset.card_erase_of_mem hy_in1
    have h3 : M'.card = M2.card - 1 := Finset.card_erase_of_mem hz_in2
    omega
  have hw_er : w ∈ MVerts M' := mem_MVerts_of_sym2_mem hw_in3
  have hmw_er : mate M w ∈ MVerts M' := by
    rw [← mate_of_subset hM hsub hw_er]
    exact mate_mem_MVerts hw_er
  have hmmw : mate M' (mate M w) = w := by
    rw [mate_of_subset hM hsub hmw_er, mate_mate hM hw]
  by_cases hex : ∃ r P, IsXMPath G M' (mate M w) r (2 * k - 5) P
  · obtain ⟨r, P, hP⟩ := hex
    have hr' : r ∈ MVerts M' := hP.verts_sub r hP.last_mem
    have hmr_eq : mate M' r = mate M r := mate_of_subset hM hsub hr'
    have hr_mv : r ∈ MVerts M := mem_MVerts_of_mem_subset hsub hr'
    have hr'_not : mate M r ∉ P := hmr_eq ▸ hP.end_mate_not_mem hM'
    have hP_edge_M' : ∀ v ∈ P, s(v, mate M v) ∈ M' := fun v hv => by
      have hv' := hP.verts_sub v hv
      rw [← mate_of_subset hM hsub hv']
      exact mate_spec hv'
    have hr_mem_M' : s(r, mate M r) ∈ M' := hP_edge_M' r hP.last_mem
    have hxr_e : s(x, mate M x) ≠ s(r, mate M r) := fun h =>
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr_mem_M'))).1 h.symm
    have hyr_e : s(y, mate M y) ≠ s(r, mate M r) := fun h =>
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr_mem_M')).1 h.symm
    have hzr_e : s(z, mate M z) ≠ s(r, mate M r) := fun h =>
      (Finset.mem_erase.mp hr_mem_M').1 h.symm
    have hwr_e : s(w, mate M w) ≠ s(r, mate M r) := by
      have hne := hP.end_edge_ne_start_edge hM'
      rw [hmr_eq, hmmw, @Sym2.eq_swap _ (mate M w) w] at hne
      exact hne.symm
    let base := vec5 x y z w r
    have hbase : ∀ i < 5, base i ∈ MVerts M := by
      intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
        dsimp [base, vec5] <;> assumption
    have hedge := edge5_base_inj hxy_e hxz_e hxw_e hxr_e hyz_e hyw_e hyr_e hzw_e hzr_e hwr_e
    have hout : ∀ p ∈ [(0, false), (0, true), (1, false), (1, true), (2, false), (2, true), (4, true)],
        p.1 < 5 ∧ ((∀ v ∈ P, s(v, mate M v) ≠ s(base p.1, mate M (base p.1))) ∨
          (base p.1 = r ∧ p.2 = true)) := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨by omega, Or.inl fun v hv heq => ?_⟩
        have hm := hP_edge_M' v hv; rw [heq] at hm
        exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))).1 rfl
      · refine ⟨by omega, Or.inl fun v hv heq => ?_⟩
        have hm := hP_edge_M' v hv; rw [heq] at hm
        exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))).1 rfl
      · refine ⟨by omega, Or.inl fun v hv heq => ?_⟩
        have hm := hP_edge_M' v hv; rw [heq] at hm
        exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1 rfl
      · refine ⟨by omega, Or.inl fun v hv heq => ?_⟩
        have hm := hP_edge_M' v hv; rw [heq] at hm
        exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1 rfl
      · refine ⟨by omega, Or.inl fun v hv heq => ?_⟩
        have hm := hP_edge_M' v hv; rw [heq] at hm
        exact (Finset.mem_erase.mp hm).1 rfl
      · refine ⟨by omega, Or.inl fun v hv heq => ?_⟩
        have hm := hP_edge_M' v hv; rw [heq] at hm
        exact (Finset.mem_erase.mp hm).1 rfl
      · exact ⟨by omega, Or.inr ⟨rfl, rfl⟩⟩
    have hP_len : P.length = 2 * k - 4 := by have := hP.length_eq; omega
    rcases strongAdj_matching_edges hM hS hr_mv hx hxr_e.symm with hrx | hrx' | hr'x | hr'x'
    · obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP.head_eq hP.last_eq hP.nodup hP.chain hr'_not
        hbase hedge [(0, false), (1, false), (1, true), (2, true)] (List.cons_ne_nil _ _)
        (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp)
        (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl <;> simp))
        (List.isChain_cons_cons.mpr ⟨by exact hxy,
          List.isChain_cons_cons.mpr ⟨by exact mate_adj hM hy,
          List.isChain_cons_cons.mpr ⟨by exact hyz', .singleton _⟩⟩⟩)
        (by exact hrx) (by exact hzw')
      exact ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩
    · obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP.head_eq hP.last_eq hP.nodup hP.chain hr'_not
        hbase hedge [(0, true), (0, false), (2, false), (2, true)] (List.cons_ne_nil _ _)
        (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp)
        (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl <;> simp))
        (List.isChain_cons_cons.mpr ⟨by exact (mate_adj hM hx).symm,
          List.isChain_cons_cons.mpr ⟨by exact hxz,
          List.isChain_cons_cons.mpr ⟨by exact mate_adj hM hz, .singleton _⟩⟩⟩)
        (by exact hrx') (by exact hzw')
      exact ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩
    · obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP.head_eq hP.last_eq hP.nodup hP.chain hr'_not
        hbase hedge [(4, true), (0, false), (2, false), (2, true)] (List.cons_ne_nil _ _)
        (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp)
        (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl <;> simp))
        (List.isChain_cons_cons.mpr ⟨by exact hr'x,
          List.isChain_cons_cons.mpr ⟨by exact hxz,
          List.isChain_cons_cons.mpr ⟨by exact mate_adj hM hz, .singleton _⟩⟩⟩)
        (by exact mate_adj hM hr_mv) (by exact hzw')
      exact ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩
    · obtain ⟨u, p, hp, hplen⟩ := glue_tagged_tail hM hP.head_eq hP.last_eq hP.nodup hP.chain hr'_not
        hbase hedge [(4, true), (0, true), (0, false), (1, false)] (List.cons_ne_nil _ _)
        (by simp only [hP_len, List.length_cons, List.length_nil]; omega) (by simp)
        (fun p hp => hout p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl <;> simp))
        (List.isChain_cons_cons.mpr ⟨by exact hr'x',
          List.isChain_cons_cons.mpr ⟨by exact (mate_adj hM hx).symm,
          List.isChain_cons_cons.mpr ⟨by exact hxy, .singleton _⟩⟩⟩)
        (by exact mate_adj hM hr_mv) (by exact hyw')
      exact ⟨u, p, hp, by simp only [hplen, hP_len, List.length_cons, List.length_nil]; omega⟩
  · have hdich := xmPath_failure_cases hM' hS' (by omega) hmw_er (by omega) (by omega) hex
    rcases hdich with ⟨hL1, _⟩ | ⟨hL2, _⟩ | ⟨hL3, hsp⟩
    · omega
    · omega
    · have hk4' : k = 4 := by omega
      subst hk4'
      rw [hmmw] at hsp
      obtain ⟨a, b, c, ha_er, hb_er, hc_er, hab_e, hac_e, hbc_e, hab, hac, hbc⟩ :=
        special_card5_has_triangle hM' (by omega) hsp
      have ha_mv : a ∈ MVerts M := mem_MVerts_of_mem_subset hsub ha_er
      have hb_mv : b ∈ MVerts M := mem_MVerts_of_mem_subset hsub hb_er
      have hc_mv : c ∈ MVerts M := mem_MVerts_of_mem_subset hsub hc_er
      rw [mate_of_subset hM hsub ha_er, mate_of_subset hM hsub hb_er] at hab_e
      rw [mate_of_subset hM hsub ha_er, mate_of_subset hM hsub hc_er] at hac_e
      rw [mate_of_subset hM hsub hb_er, mate_of_subset hM hsub hc_er] at hbc_e
      exact claim44_triangle (by omega) hM hS hcard ha_mv hb_mv hc_mv hab_e hac_e hbc_e hab hac hbc

/-- Lemma 11.2 (Claim 4.5): a 4-edge fan `(x; y, z, w)` with `y'z', z'w' ∈ E(G)` yields `C_{2k}`. -/
theorem claim45_P3_primes {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
    (hk : 3 ≤ k) (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hcard : M.card = 2 * k)
    {x y z w : V}
    (hx : x ∈ MVerts M) (hy : y ∈ MVerts M) (hz : z ∈ MVerts M) (hw : w ∈ MVerts M)
    (hxy_e : s(x, mate M x) ≠ s(y, mate M y))
    (hxz_e : s(x, mate M x) ≠ s(z, mate M z))
    (hxw_e : s(x, mate M x) ≠ s(w, mate M w))
    (hyz_e : s(y, mate M y) ≠ s(z, mate M z))
    (hyw_e : s(y, mate M y) ≠ s(w, mate M w))
    (hzw_e : s(z, mate M z) ≠ s(w, mate M w))
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hxw : G.Adj x w)
    (hyz' : G.Adj (mate M y) (mate M z)) (hzw' : G.Adj (mate M z) (mate M w)) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k := by
  rcases (by omega : k = 3 ∨ 4 ≤ k) with rfl | hk4
  · let base := vec4 x y z w
    have hbase : ∀ i < 4, base i ∈ MVerts M := by
      intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        dsimp [base, vec4] <;> assumption
    have hedge := edge4_inj hxy_e hxz_e hxw_e hyz_e hyw_e hzw_e
    refine cycle6_tagged hM hbase hedge [(0, false), (1, false), (1, true), (2, true), (3, true), (3, false)]
      (List.cons_ne_nil _ _) rfl (by simp) (by simp) ?_ (by exact hxw.symm)
    refine List.isChain_cons_cons.mpr ⟨by exact hxy,
      List.isChain_cons_cons.mpr ⟨by exact mate_adj hM hy,
      List.isChain_cons_cons.mpr ⟨by exact hyz',
      List.isChain_cons_cons.mpr ⟨by exact hzw',
      List.isChain_cons_cons.mpr ⟨by exact (mate_adj hM hw).symm,
        .singleton _⟩⟩⟩⟩⟩
  · by_contra hC2k
    have hyw_n : ¬ G.Adj y w := fun hyw =>
      hC2k (claim44_triangle hk hM hS hcard hx hy hw hxy_e hxw_e hyw_e hxy hxw hyw)
    have hyw'_n : ¬ G.Adj (mate M y) (mate M w) := by
      intro hyw'
      have hy'z'_e : s(mate M y, mate M (mate M y)) ≠ s(mate M z, mate M (mate M z)) := by
        rwa [mate_mate hM hy, mate_mate hM hz, Sym2.eq_swap, @Sym2.eq_swap _ (mate M z) z]
      have hy'w'_e : s(mate M y, mate M (mate M y)) ≠ s(mate M w, mate M (mate M w)) := by
        rwa [mate_mate hM hy, mate_mate hM hw, Sym2.eq_swap, @Sym2.eq_swap _ (mate M w) w]
      have hz'w'_e : s(mate M z, mate M (mate M z)) ≠ s(mate M w, mate M (mate M w)) := by
        rwa [mate_mate hM hz, mate_mate hM hw, Sym2.eq_swap, @Sym2.eq_swap _ (mate M w) w]
      exact hC2k (claim44_triangle hk hM hS hcard (mate_mem_MVerts hy) (mate_mem_MVerts hz)
        (mate_mem_MVerts hw) hy'z'_e hy'w'_e hz'w'_e hyz' hyw' hzw')
    rcases strongAdj_matching_edges hM hS hy hw hyw_e with hyw | hyw' | hwy' | hy'w'
    · exact hyw_n hyw
    · exact hC2k (claim45_aux hk4 hM hS hcard hx hy hz hw hxy_e hxz_e hxw_e hyz_e hyw_e hzw_e
        hxy hxz hyz' hzw' hyw')
    · exact hC2k (claim45_aux hk4 hM hS hcard hx hw hz hy hxw_e hxz_e hxy_e hzw_e.symm hyw_e.symm hyz_e.symm
        hxw hxz hzw'.symm hyz'.symm hwy'.symm)
    · exact hyw'_n hy'w'

/-- Corollary 11.3 (Universal Claim 4.5, Defect L2 fixed): for every `x` and every valid
    `x`-transversal `W`, if `G[W']` contains a `P_3`, `G` contains a `C_{2k}`. -/
theorem claim45_transversal_no_P3 {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
    (hk : 3 ≤ k) (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hcard : M.card = 2 * k)
    {x : V} (hx : x ∈ MVerts M) {W : Finset V} (hW : IsTransversal G M x W)
    (hP3 : ∃ y ∈ W, ∃ z ∈ W, ∃ w ∈ W, y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
      G.Adj (mate M y) (mate M z) ∧ G.Adj (mate M z) (mate M w)) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k := by
  obtain ⟨y, hy, z, hz, w, hw, hyz_ne, hyw_ne, hzw_ne, hyz', hzw'⟩ := hP3
  have hy_mv : y ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp (hW.1 y hy).1).1
  have hz_mv : z ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp (hW.1 z hz).1).1
  have hw_mv : w ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp (hW.1 w hw).1).1
  have hxy_e : s(x, mate M x) ≠ s(y, mate M y) := edge_ne_of_mem_MVerts_erase hM hx (hW.1 y hy).1
  have hxz_e : s(x, mate M x) ≠ s(z, mate M z) := edge_ne_of_mem_MVerts_erase hM hx (hW.1 z hz).1
  have hxw_e : s(x, mate M x) ≠ s(w, mate M w) := edge_ne_of_mem_MVerts_erase hM hx (hW.1 w hw).1
  have hyz_e : s(y, mate M y) ≠ s(z, mate M z) := fun h => hyz_ne (hW.2 y hy z hz h)
  have hyw_e : s(y, mate M y) ≠ s(w, mate M w) := fun h => hyw_ne (hW.2 y hy w hw h)
  have hzw_e : s(z, mate M z) ≠ s(w, mate M w) := fun h => hzw_ne (hW.2 z hz w hw h)
  exact claim45_P3_primes hk hM hS hcard hx hy_mv hz_mv hw_mv hxy_e hxz_e hxw_e
    hyz_e hyw_e hzw_e (hW.1 y hy).2 (hW.1 z hz).2 (hW.1 w hw).2 hyz' hzw'

#print axioms IsTransversal
#print axioms claim44_P3
#print axioms claim44_triangle
#print axioms claim44_transversal_indep
#print axioms claim45_aux
#print axioms claim45_P3_primes
#print axioms claim45_transversal_no_P3

end CCKP43
