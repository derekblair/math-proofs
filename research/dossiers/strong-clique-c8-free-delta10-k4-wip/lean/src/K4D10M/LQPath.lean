module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Sym.Sym2
public import K4D10S.LQD

/-!
K4D10M.LQPath — Lemma Q's path facts for a Mathlib graph D on a 5-set Q missing ≤ 2 edges (native, Neon review pending).
Hypothesis `Miss D Q M`: |M| ≤ 2 and every non-adjacent pair of distinct vertices of Q is in M.
* `lq_p3`: distinct p, q ∈ Q are joined by a D-path p m q inside Q.
* `lq_p4`: … and by a D-path p a b q inside Q.
* `lq_ham`: for S, T ⊆ Q with |S|, |T| ≥ 3 there is a Hamilton D-path of Q from some s ∈ S to some t ∈ T.
Proof: relabel Q as 0…4, the Bool graph g has ≤ 2 non-edges, and the PathCert certificates (K4D10S.LQ) give the walk.
-/

@[expose] public section
namespace K4D10M.LQ
open SimpleGraph K4D10S.PC

variable {V : Type*} [DecidableEq V]

def Miss (D : SimpleGraph V) (Q : Finset V) (M : Finset (Sym2 V)) : Prop :=
  M.card ≤ 2 ∧ ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ¬ D.Adj p q → s(p, q) ∈ M

variable (D : SimpleGraph V) (Q : Finset V) (hQ : Q.card = 5)

noncomputable def E (i : Nat) : V :=
  if h : i < 5 then ((Q.equivFinOfCardEq hQ).symm ⟨i, h⟩).1 else ((Q.equivFinOfCardEq hQ).symm ⟨0, by omega⟩).1

theorem E_mem (i : Nat) : E Q hQ i ∈ Q := by
  unfold E; split_ifs <;> exact Subtype.property _

theorem E_inj {i j : Nat} (hi : i < 5) (hj : j < 5) (h : E Q hQ i = E Q hQ j) : i = j := by
  unfold E at h
  rw [dif_pos hi, dif_pos hj] at h
  have := (Q.equivFinOfCardEq hQ).symm.injective (Subtype.ext h)
  exact congrArg Fin.val this

theorem E_surj (v : V) (hv : v ∈ Q) : ∃ i, i < 5 ∧ E Q hQ i = v := by
  refine ⟨((Q.equivFinOfCardEq hQ) ⟨v, hv⟩).val, ((Q.equivFinOfCardEq hQ) ⟨v, hv⟩).isLt, ?_⟩
  unfold E
  rw [dif_pos ((Q.equivFinOfCardEq hQ) ⟨v, hv⟩).isLt]
  simp

noncomputable def gQ (a b : Nat) : Bool := by
  classical
  exact if a < 5 ∧ b < 5 then decide (D.Adj (E Q hQ a) (E Q hQ b)) else false

theorem gQ_true {a b : Nat} : gQ D Q hQ a b = true ↔ a < 5 ∧ b < 5 ∧ D.Adj (E Q hQ a) (E Q hQ b) := by
  classical
  unfold gQ
  split_ifs with h
  · simp [h]
  · simp only [Bool.false_eq_true, false_iff]; intro h'; exact h ⟨h'.1, h'.2.1⟩

theorem gQ_symm (a b : Nat) : gQ D Q hQ a b = gQ D Q hQ b a := by
  apply Bool.eq_iff_iff.mpr
  rw [gQ_true, gQ_true]
  exact ⟨fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩

theorem allPairs5_nodup : (allPairs 5).Nodup := by decide
theorem allPairs5_lt : ∀ p ∈ allPairs 5, p.1 < p.2 ∧ p.2 < 5 := by decide

theorem nonedges_le (M : Finset (Sym2 V)) (hM : Miss D Q M) : nonedges 5 (gQ D Q hQ) ≤ 2 := by
  classical
  unfold nonedges
  set L := (allPairs 5).filter (fun p => !gQ D Q hQ p.1 p.2)
  have hnd : L.Nodup := allPairs5_nodup.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine le_trans (Finset.card_le_card_of_injOn (fun p => s(E Q hQ p.1, E Q hQ p.2)) ?_ ?_) hM.1
  · intro p hp
    have hp' := List.mem_toFinset.1 hp
    obtain ⟨hpa, hpg⟩ := List.mem_filter.1 hp'
    have hlt := allPairs5_lt p hpa
    refine hM.2 _ (E_mem Q hQ _) _ (E_mem Q hQ _) (fun e => ?_) (fun hadj => ?_)
    · have := E_inj Q hQ (by omega) hlt.2 e; omega
    · have : gQ D Q hQ p.1 p.2 = true := (gQ_true D Q hQ).2 ⟨by omega, hlt.2, hadj⟩
      simp [this] at hpg
  · intro p hp r hr h
    have hp' := allPairs5_lt p (List.mem_filter.1 (List.mem_toFinset.1 hp)).1
    have hr' := allPairs5_lt r (List.mem_filter.1 (List.mem_toFinset.1 hr)).1
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := E_inj Q hQ (by omega) (by omega) h1
      have := E_inj Q hQ (by omega) (by omega) h2
      exact Prod.ext (by omega) (by omega)
    · have := E_inj Q hQ (by omega) (by omega) h1
      have := E_inj Q hQ (by omega) (by omega) h2
      omega

theorem walk_adj {a b : Nat} (h : gQ D Q hQ a b = true) : D.Adj (E Q hQ a) (E Q hQ b) :=
  ((gQ_true D Q hQ).1 h).2.2

include hQ in
theorem lq_p3 (M : Finset (Sym2 V)) (hM : Miss D Q M) (p q : V) (hp : p ∈ Q) (hq : q ∈ Q) (hpq : p ≠ q) :
    ∃ m ∈ Q, m ≠ p ∧ m ≠ q ∧ D.Adj p m ∧ D.Adj m q := by
  obtain ⟨i, hi, rfl⟩ := E_surj Q hQ p hp
  obtain ⟨j, hj, rfl⟩ := E_surj Q hQ q hq
  have hij : i ≠ j := fun e => hpq (by rw [e])
  obtain ⟨w, hok, hw⟩ := K4D10S.LQ.p3ex _ (gQ_symm D Q hQ) (nonedges_le D Q hQ M hM) i j hi hj hij
  rcases w with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, t⟩⟩⟩⟩ <;> simp [okPath, nodupN] at hok
  have hx : x = i := by omega
  have hz : z = j := by omega
  subst hx hz
  have hy5 : y < 5 := by omega
  simp only [walk] at hw
  refine ⟨E Q hQ y, E_mem Q hQ y, fun e => ?_, fun e => ?_, walk_adj D Q hQ hw.1, walk_adj D Q hQ hw.2.1⟩
  · have := E_inj Q hQ hy5 hi e; omega
  · have := E_inj Q hQ hy5 hj e; omega

include hQ in
theorem E_ne {a b : Nat} (ha : a < 5) (hb : b < 5) (h : a ≠ b) : E Q hQ a ≠ E Q hQ b :=
  fun e => h (E_inj Q hQ ha hb e)

include hQ in
theorem lq_p4 (M : Finset (Sym2 V)) (hM : Miss D Q M) (p q : V) (hp : p ∈ Q) (hq : q ∈ Q) (hpq : p ≠ q) :
    ∃ a ∈ Q, ∃ b ∈ Q, a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q ∧ a ≠ b ∧ D.Adj p a ∧ D.Adj a b ∧ D.Adj b q := by
  obtain ⟨i, hi, rfl⟩ := E_surj Q hQ p hp
  obtain ⟨j, hj, rfl⟩ := E_surj Q hQ q hq
  have hij : i ≠ j := fun e => hpq (by rw [e])
  obtain ⟨w, hok, hw⟩ := K4D10S.LQ.p4ex _ (gQ_symm D Q hQ) (nonedges_le D Q hQ M hM) i j hi hj hij
  rcases w with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | ⟨r, t⟩⟩⟩⟩⟩ <;> simp [okPath, nodupN] at hok
  have hx : x = i := by omega
  have hu : u = j := by omega
  subst hx hu
  have hy5 : y < 5 := by omega
  have hz5 : z < 5 := by omega
  simp only [walk] at hw
  exact ⟨E Q hQ y, E_mem Q hQ y, E Q hQ z, E_mem Q hQ z, E_ne Q hQ hy5 hi (by omega), E_ne Q hQ hy5 hj (by omega),
    E_ne Q hQ hz5 hi (by omega), E_ne Q hQ hz5 hj (by omega), E_ne Q hQ hy5 hz5 (by omega),
    walk_adj D Q hQ hw.1, walk_adj D Q hQ hw.2.1, walk_adj D Q hQ hw.2.2.1⟩

include hQ in
theorem idx3 (S : Finset V) (hSQ : S ⊆ Q) (hS : 3 ≤ S.card) :
    ∃ l ∈ K4D10S.LQ.subs3, ∀ x ∈ l, x < 5 ∧ E Q hQ x ∈ S := by
  obtain ⟨s1, h1, s2, h2, s3, h3, d12, d13, d23⟩ := Finset.two_lt_card.1 (by omega : 2 < S.card)
  obtain ⟨i1, hi1, rfl⟩ := E_surj Q hQ s1 (hSQ h1)
  obtain ⟨i2, hi2, rfl⟩ := E_surj Q hQ s2 (hSQ h2)
  obtain ⟨i3, hi3, rfl⟩ := E_surj Q hQ s3 (hSQ h3)
  obtain ⟨l, hl, hcov⟩ := K4D10S.LQ.subs3_cover i1 i2 i3 hi1 hi2 hi3 (fun e => d12 (by rw [e]))
    (fun e => d13 (by rw [e])) (fun e => d23 (by rw [e]))
  refine ⟨l, hl, fun x hx => ?_⟩
  rcases hcov x hx with rfl | rfl | rfl
  · exact ⟨hi1, h1⟩
  · exact ⟨hi2, h2⟩
  · exact ⟨hi3, h3⟩

include hQ in
theorem lq_ham (M : Finset (Sym2 V)) (hM : Miss D Q M) (S T : Finset V) (hSQ : S ⊆ Q) (hTQ : T ⊆ Q)
    (hS : 3 ≤ S.card) (hT : 3 ≤ T.card) :
    ∃ v0 v1 v2 v3 v4 : V, v0 ∈ S ∧ v4 ∈ T ∧ v1 ∈ Q ∧ v2 ∈ Q ∧ v3 ∈ Q ∧ [v0, v1, v2, v3, v4].Nodup ∧
      D.Adj v0 v1 ∧ D.Adj v1 v2 ∧ D.Adj v2 v3 ∧ D.Adj v3 v4 := by
  obtain ⟨l, hl, hlS⟩ := idx3 Q hQ S hSQ hS
  obtain ⟨l', hl', hlT⟩ := idx3 Q hQ T hTQ hT
  obtain ⟨w, hok, hw⟩ := K4D10S.LQ.hex _ (gQ_symm D Q hQ) (nonedges_le D Q hQ M hM) l l' hl hl'
  rcases w with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨r, t⟩⟩⟩⟩⟩⟩ <;> simp [okHam, nodupN] at hok
  have h0 : a0 ∈ l := by first | tauto | (simp_all)
  have h4 : a4 ∈ l' := by first | tauto | (simp_all)
  simp only [walk] at hw
  have hm0 := hlS a0 h0
  have hm4 := hlT a4 h4
  refine ⟨E Q hQ a0, E Q hQ a1, E Q hQ a2, E Q hQ a3, E Q hQ a4, hm0.2, hm4.2, E_mem Q hQ _, E_mem Q hQ _,
    E_mem Q hQ _, ?_, walk_adj D Q hQ hw.1, walk_adj D Q hQ hw.2.1, walk_adj D Q hQ hw.2.2.1,
    walk_adj D Q hQ hw.2.2.2.1⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> exact E_ne Q hQ (by omega) (by omega) (by omega)

end K4D10M.LQ
end
