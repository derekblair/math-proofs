module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Sym.Sym2
public import K4D10S.K7D

/-!
K4D10M.K7Path — K7C's path facts (PROOF_K4D10 §A, HC7-3) for a Mathlib graph G on a 7-set K missing ≤ 3 pairs
(native, Neon review pending). `Miss3 G K M`: |M| ≤ 3 and every non-adjacent pair of distinct vertices of K is in M.
* `k7_ham`: distinct p, q ∈ K are joined by a Hamilton path of G[K] (K7 − M is Hamilton-connected).
* `k7_p6`: distinct p, q ∈ K are joined by a 6-vertex path inside K.
Proof: relabel K as 0…6; the PathCert certificates K4D10S.K7 (kernel-checked, no decide over graphs) give the walk.
-/

@[expose] public section
namespace K4D10M.K7
open SimpleGraph K4D10S.PC

variable {V : Type*} [DecidableEq V]

def Miss3 (G : SimpleGraph V) (K : Finset V) (M : Finset (Sym2 V)) : Prop :=
  M.card ≤ 3 ∧ ∀ p ∈ K, ∀ q ∈ K, p ≠ q → ¬ G.Adj p q → s(p, q) ∈ M

variable (G : SimpleGraph V) (K : Finset V) (hK : K.card = 7)

noncomputable def E (i : Nat) : V :=
  if h : i < 7 then ((K.equivFinOfCardEq hK).symm ⟨i, h⟩).1 else ((K.equivFinOfCardEq hK).symm ⟨0, by omega⟩).1

theorem E_mem (i : Nat) : E K hK i ∈ K := by
  unfold E; split_ifs <;> exact Subtype.property _

theorem E_inj {i j : Nat} (hi : i < 7) (hj : j < 7) (h : E K hK i = E K hK j) : i = j := by
  unfold E at h
  rw [dif_pos hi, dif_pos hj] at h
  have := (K.equivFinOfCardEq hK).symm.injective (Subtype.ext h)
  exact congrArg Fin.val this

theorem E_surj (v : V) (hv : v ∈ K) : ∃ i, i < 7 ∧ E K hK i = v := by
  refine ⟨((K.equivFinOfCardEq hK) ⟨v, hv⟩).val, ((K.equivFinOfCardEq hK) ⟨v, hv⟩).isLt, ?_⟩
  unfold E
  rw [dif_pos ((K.equivFinOfCardEq hK) ⟨v, hv⟩).isLt]
  simp

include hK in
theorem E_ne {a b : Nat} (ha : a < 7) (hb : b < 7) (h : a ≠ b) : E K hK a ≠ E K hK b :=
  fun e => h (E_inj K hK ha hb e)

noncomputable def gK (a b : Nat) : Bool := by
  classical
  exact if a < 7 ∧ b < 7 then decide (G.Adj (E K hK a) (E K hK b)) else false

theorem gK_true {a b : Nat} : gK G K hK a b = true ↔ a < 7 ∧ b < 7 ∧ G.Adj (E K hK a) (E K hK b) := by
  classical
  unfold gK
  split_ifs with h
  · simp [h]
  · simp only [Bool.false_eq_true, false_iff]; intro h'; exact h ⟨h'.1, h'.2.1⟩

theorem gK_symm (a b : Nat) : gK G K hK a b = gK G K hK b a := by
  apply Bool.eq_iff_iff.mpr
  rw [gK_true, gK_true]
  exact ⟨fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩

theorem allPairs7_nodup : (allPairs 7).Nodup := by decide
theorem allPairs7_lt : ∀ p ∈ allPairs 7, p.1 < p.2 ∧ p.2 < 7 := by decide

theorem nonedges_le (M : Finset (Sym2 V)) (hM : Miss3 G K M) : nonedges 7 (gK G K hK) ≤ 3 := by
  classical
  unfold nonedges
  set L := (allPairs 7).filter (fun p => !gK G K hK p.1 p.2)
  have hnd : L.Nodup := allPairs7_nodup.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine le_trans (Finset.card_le_card_of_injOn (fun p => s(E K hK p.1, E K hK p.2)) ?_ ?_) hM.1
  · intro p hp
    have hp' := List.mem_toFinset.1 hp
    obtain ⟨hpa, hpg⟩ := List.mem_filter.1 hp'
    have hlt := allPairs7_lt p hpa
    refine hM.2 _ (E_mem K hK _) _ (E_mem K hK _) (fun e => ?_) (fun hadj => ?_)
    · have := E_inj K hK (by omega) hlt.2 e; omega
    · have : gK G K hK p.1 p.2 = true := (gK_true G K hK).2 ⟨by omega, hlt.2, hadj⟩
      simp [this] at hpg
  · intro p hp r hr h
    have hp' := allPairs7_lt p (List.mem_filter.1 (List.mem_toFinset.1 hp)).1
    have hr' := allPairs7_lt r (List.mem_filter.1 (List.mem_toFinset.1 hr)).1
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := E_inj K hK (by omega) (by omega) h1
      have := E_inj K hK (by omega) (by omega) h2
      exact Prod.ext (by omega) (by omega)
    · have := E_inj K hK (by omega) (by omega) h1
      have := E_inj K hK (by omega) (by omega) h2
      omega

theorem walk_adj {a b : Nat} (h : gK G K hK a b = true) : G.Adj (E K hK a) (E K hK b) :=
  ((gK_true G K hK).1 h).2.2

theorem nodup_of_nodupN : ∀ w : List Nat, nodupN w = true → w.Nodup
  | [], _ => List.nodup_nil
  | x :: t, h => by
    simp only [nodupN, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_any_beq] at h
    refine List.nodup_cons.2 ⟨fun hx => ?_, nodup_of_nodupN t h.2⟩
    have : t.any (fun y => x == y) = true := List.any_eq_true.2 ⟨x, hx, beq_self_eq_true x⟩
    rw [this] at h; exact absurd h.1 (by decide)

theorem okPathN_spec {n L p q : Nat} {w : List Nat} (h : okPathN n L p q w = true) :
    w.length = L ∧ w.Nodup ∧ (∀ x ∈ w, x < n) ∧ w.head? = some p ∧ w.getLast? = some q := by
  simp only [okPathN, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, nodup_of_nodupN w h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem map_nodup {w : List Nat} (hnd : w.Nodup) (hlt : ∀ x ∈ w, x < 7) : (w.map (E K hK)).Nodup :=
  hnd.map_on (fun x hx y hy e => E_inj K hK (hlt x hx) (hlt y hy) e)

/-- Hamilton path for indices i < j -/
theorem ham_lt (M : Finset (Sym2 V)) (hM : Miss3 G K M) (i j : Nat) (hij : i < j) (hj : j < 7) :
    ∃ v1 v2 v3 v4 v5 : V, v1 ∈ K ∧ v2 ∈ K ∧ v3 ∈ K ∧ v4 ∈ K ∧ v5 ∈ K ∧
      [E K hK i, v1, v2, v3, v4, v5, E K hK j].Nodup ∧ G.Adj (E K hK i) v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧
      G.Adj v3 v4 ∧ G.Adj v4 v5 ∧ G.Adj v5 (E K hK j) := by
  obtain ⟨w, hok, hw⟩ := K4D10S.K7.p7ex _ (gK_symm G K hK) (nonedges_le G K hK M hM) i j hij hj
  obtain ⟨hlen, hnd, hlt, hh, hl⟩ := okPathN_spec hok
  have hm := map_nodup K hK hnd hlt
  rcases w with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨r, t⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  simp only [List.head?_cons, Option.some.injEq] at hh
  simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
  subst hh hl
  simp only [walk] at hw
  exact ⟨E K hK a1, E K hK a2, E K hK a3, E K hK a4, E K hK a5, E_mem K hK _, E_mem K hK _, E_mem K hK _,
    E_mem K hK _, E_mem K hK _, hm, walk_adj G K hK hw.1, walk_adj G K hK hw.2.1, walk_adj G K hK hw.2.2.1,
    walk_adj G K hK hw.2.2.2.1, walk_adj G K hK hw.2.2.2.2.1, walk_adj G K hK hw.2.2.2.2.2.1⟩

/-- 6-vertex path for indices i < j -/
theorem p6_lt (M : Finset (Sym2 V)) (hM : Miss3 G K M) (i j : Nat) (hij : i < j) (hj : j < 7) :
    ∃ v1 v2 v3 v4 : V, v1 ∈ K ∧ v2 ∈ K ∧ v3 ∈ K ∧ v4 ∈ K ∧
      [E K hK i, v1, v2, v3, v4, E K hK j].Nodup ∧ G.Adj (E K hK i) v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧
      G.Adj v3 v4 ∧ G.Adj v4 (E K hK j) := by
  obtain ⟨w, hok, hw⟩ := K4D10S.K7.p6ex _ (gK_symm G K hK) (nonedges_le G K hK M hM) i j hij hj
  obtain ⟨hlen, hnd, hlt, hh, hl⟩ := okPathN_spec hok
  have hm := map_nodup K hK hnd hlt
  rcases w with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨r, t⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  simp only [List.head?_cons, Option.some.injEq] at hh
  simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
  subst hh hl
  simp only [walk] at hw
  exact ⟨E K hK a1, E K hK a2, E K hK a3, E K hK a4, E_mem K hK _, E_mem K hK _, E_mem K hK _,
    E_mem K hK _, hm, walk_adj G K hK hw.1, walk_adj G K hK hw.2.1, walk_adj G K hK hw.2.2.1,
    walk_adj G K hK hw.2.2.2.1, walk_adj G K hK hw.2.2.2.2.1⟩

include hK in
/-- **HC7-3**: K7 − M (|M| ≤ 3) is Hamilton-connected. -/
theorem k7_ham (M : Finset (Sym2 V)) (hM : Miss3 G K M) (p q : V) (hp : p ∈ K) (hq : q ∈ K) (hpq : p ≠ q) :
    ∃ v1 v2 v3 v4 v5 : V, v1 ∈ K ∧ v2 ∈ K ∧ v3 ∈ K ∧ v4 ∈ K ∧ v5 ∈ K ∧
      [p, v1, v2, v3, v4, v5, q].Nodup ∧ G.Adj p v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧
      G.Adj v3 v4 ∧ G.Adj v4 v5 ∧ G.Adj v5 q := by
  obtain ⟨i, hi, rfl⟩ := E_surj K hK p hp
  obtain ⟨j, hj, rfl⟩ := E_surj K hK q hq
  rcases Nat.lt_or_gt_of_ne (fun e : i = j => hpq (by rw [e])) with h | h
  · exact ham_lt G K hK M hM i j h hj
  · obtain ⟨v1, v2, v3, v4, v5, m1, m2, m3, m4, m5, hnd, e1, e2, e3, e4, e5, e6⟩ := ham_lt G K hK M hM j i h hi
    refine ⟨v5, v4, v3, v2, v1, m5, m4, m3, m2, m1, ?_, e6.symm, e5.symm, e4.symm, e3.symm, e2.symm, e1.symm⟩
    have := List.nodup_reverse.2 hnd
    simpa using this

include hK in
/-- 6-vertex paths in K7 − M (|M| ≤ 3). -/
theorem k7_p6 (M : Finset (Sym2 V)) (hM : Miss3 G K M) (p q : V) (hp : p ∈ K) (hq : q ∈ K) (hpq : p ≠ q) :
    ∃ v1 v2 v3 v4 : V, v1 ∈ K ∧ v2 ∈ K ∧ v3 ∈ K ∧ v4 ∈ K ∧
      [p, v1, v2, v3, v4, q].Nodup ∧ G.Adj p v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧ G.Adj v4 q := by
  obtain ⟨i, hi, rfl⟩ := E_surj K hK p hp
  obtain ⟨j, hj, rfl⟩ := E_surj K hK q hq
  rcases Nat.lt_or_gt_of_ne (fun e : i = j => hpq (by rw [e])) with h | h
  · exact p6_lt G K hK M hM i j h hj
  · obtain ⟨v1, v2, v3, v4, m1, m2, m3, m4, hnd, e1, e2, e3, e4, e5⟩ := p6_lt G K hK M hM j i h hi
    refine ⟨v4, v3, v2, v1, m4, m3, m2, m1, ?_, e5.symm, e4.symm, e3.symm, e2.symm, e1.symm⟩
    have := List.nodup_reverse.2 hnd
    simpa using this

end K4D10M.K7
end
