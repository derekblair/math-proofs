module

public import K4D10M.K7Path
public import K4D10Y.K75D

/-!
K4D10Y.Path5 — 5-vertex paths in a 7-set missing ≤ 4 pairs (for the (3,4) [3,1] case; native, Neon review pending).
`Miss4 G K M`: |M| ≤ 4 and every non-adjacent pair of distinct vertices of K is in M.
`k7_p5`: distinct p, q ∈ K are joined by a path p v1 v2 v3 q inside K. Proof: relabel K as 0…6 (K4D10M.K7.E) and use
the kernel-checked PathCert certificates K4D10Y.K75 (pathcert/genk75.py; no decide over graphs).
-/

@[expose] public section
namespace K4D10Y
open SimpleGraph K4D10S.PC K4D10M.K7

variable {V : Type*} [DecidableEq V]

def Miss4 (G : SimpleGraph V) (K : Finset V) (M : Finset (Sym2 V)) : Prop :=
  M.card ≤ 4 ∧ ∀ p ∈ K, ∀ q ∈ K, p ≠ q → ¬ G.Adj p q → s(p, q) ∈ M

variable (G : SimpleGraph V) (K : Finset V) (hK : K.card = 7)

theorem nonedges_le4 (M : Finset (Sym2 V)) (hM : Miss4 G K M) : nonedges 7 (gK G K hK) ≤ 4 := by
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

/-- 5-vertex path for indices i < j -/
theorem p5_lt (M : Finset (Sym2 V)) (hM : Miss4 G K M) (i j : Nat) (hij : i < j) (hj : j < 7) :
    ∃ v1 v2 v3 : V, v1 ∈ K ∧ v2 ∈ K ∧ v3 ∈ K ∧
      [E K hK i, v1, v2, v3, E K hK j].Nodup ∧ G.Adj (E K hK i) v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧
      G.Adj v3 (E K hK j) := by
  obtain ⟨w, hok, hw⟩ := K4D10Y.K75.p5ex _ (gK_symm G K hK) (nonedges_le4 G K hK M hM) i j hij hj
  obtain ⟨hlen, hnd, hlt, hh, hl⟩ := okPathN_spec hok
  have hm := map_nodup K hK hnd hlt
  rcases w with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨r, t⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  simp only [List.head?_cons, Option.some.injEq] at hh
  simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
  subst hh hl
  simp only [walk] at hw
  exact ⟨E K hK a1, E K hK a2, E K hK a3, E_mem K hK _, E_mem K hK _, E_mem K hK _, hm,
    walk_adj G K hK hw.1, walk_adj G K hK hw.2.1, walk_adj G K hK hw.2.2.1, walk_adj G K hK hw.2.2.2.1⟩

include hK in
/-- 5-vertex paths in K7 − M (|M| ≤ 4). -/
theorem k7_p5 (M : Finset (Sym2 V)) (hM : Miss4 G K M) (p q : V) (hp : p ∈ K) (hq : q ∈ K) (hpq : p ≠ q) :
    ∃ v1 v2 v3 : V, v1 ∈ K ∧ v2 ∈ K ∧ v3 ∈ K ∧
      [p, v1, v2, v3, q].Nodup ∧ G.Adj p v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 q := by
  obtain ⟨i, hi, rfl⟩ := E_surj K hK p hp
  obtain ⟨j, hj, rfl⟩ := E_surj K hK q hq
  rcases Nat.lt_or_gt_of_ne (fun e : i = j => hpq (by rw [e])) with h | h
  · exact p5_lt G K hK M hM i j h hj
  · obtain ⟨v1, v2, v3, m1, m2, m3, hnd, e1, e2, e3, e4⟩ := p5_lt G K hK M hM j i h hi
    refine ⟨v3, v2, v1, m3, m2, m1, ?_, e4.symm, e3.symm, e2.symm, e1.symm⟩
    have := List.nodup_reverse.2 hnd
    simpa using this

end K4D10Y
end
