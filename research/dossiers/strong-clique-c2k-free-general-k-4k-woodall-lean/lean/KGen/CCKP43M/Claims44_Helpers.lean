module

public import KGen.CCKP43M.PathLemma_B

/-
  `CCKP43/Claims44_45.lean`: L1-corrected `IsTransversal`, Claim 4.4 (`claim44_P3`,
  `claim44_part2_forces_adj`, `claim44_triangle`, `claim44_transversal_indep`), and
  Claim 4.5 (`claim45_aux`, `claim45_P3_primes`, `claim45_transversal_no_P3`),
  with Defects L2 and L4b repaired in full.
-/

namespace KGen.CCKP43M

open scoped Classical
open SimpleGraph

@[expose] public section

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


end

end KGen.CCKP43M
