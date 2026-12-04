module

public import K4D9B.Emb9
public import K4D9B.Bank9D
public import K4D9B.SCB
import K4D9B.Can9
import K4D9B.S9.M0

/-!
K4D9B.Bank9 — B3 item 6(a) (DESIGN_REST_NEON §5.3; native, Neon review pending). Every 7-sparse 9-set `Q` of a strong clique
of a C₈-free graph with ≥ 19 C-edges has a labelling `e` of `Q` with `gl H e = has (bank9.getD k 0)` on `0..8` for a viable
bank index `k` (not one of the 13 SC-cut leaves of K4D9B.S9.M0). Chain: K4D9B.E9.stage9 (K4D9Z tree) → K4D9B.can9 (iso to
a rep) → `relabel` (transport along the iso) → `scOK_sound`.
-/

@[expose] public section
namespace K4D9B.B9
open SimpleGraph KGen K4D10F K4D10S.CS K4D10M K4D9Z K4D9B.E9 K4D9B

variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

theorem perm_surj (p : List ℕ) (hl : p.length = 9) (hnd : p.Nodup) (hlt : ∀ x ∈ p, x < 9) :
    ∀ j < 9, ∃ i < 9, p.getD i 0 = j := by
  intro j hj
  have hsub : p.toFinset ⊆ Finset.range 9 := fun x hx => Finset.mem_range.2 (hlt x (List.mem_toFinset.1 hx))
  have hc : p.toFinset.card = 9 := by rw [List.toFinset_card_of_nodup hnd, hl]
  have heq : p.toFinset = Finset.range 9 := Finset.eq_of_subset_of_card_le hsub (by simp [hc])
  have hm : j ∈ p := List.mem_toFinset.1 (heq ▸ Finset.mem_range.2 hj)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  exact ⟨i, by omega, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl⟩

/-- transport a labelling along an `isoB 9` certificate -/
theorem relabel (H : SimpleGraph V) (Q : Finset V) (e : ℕ → V) (heQ : ∀ i < 9, e i ∈ Q)
    (heinj : ∀ i < 9, ∀ j < 9, e i = e j → i = j) (hesurj : ∀ v ∈ Q, ∃ i < 9, e i = v) (s T : ℕ) (p : List ℕ)
    (hs : ∀ x y, x < 9 → y < 9 → gl H e x y = has s x y) (hiso : isoB 9 s T p = true) :
    ∃ e' : ℕ → V, (∀ i < 9, e' i ∈ Q) ∧ (∀ i < 9, ∀ j < 9, e' i = e' j → i = j) ∧ (∀ v ∈ Q, ∃ i < 9, e' i = v) ∧
      ∀ x y, x < 9 → y < 9 → gl H e' x y = has T x y := by
  classical
  unfold isoB at hiso
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hiso
  obtain ⟨⟨⟨hl, hndB⟩, hlt⟩, hh⟩ := hiso
  have hnd := K4D10M.nodup_of_nodupB p hndB
  have hget : ∀ i < 9, p.getD i 0 < 9 := fun i hi => hlt _ (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _)
  have hinj : ∀ i < 9, ∀ j < 9, p.getD i 0 = p.getD j 0 → i = j := by
    intro i hi j hj h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)] at h
    exact (List.Nodup.getElem_inj_iff hnd).1 (by simpa using h)
  have hsurj := perm_surj p hl hnd hlt
  let q : ℕ → ℕ := fun j => if h : j < 9 then Classical.choose (hsurj j h) else j
  have hq : ∀ j < 9, q j < 9 ∧ p.getD (q j) 0 = j := fun j hj => by
    simp only [q, dif_pos hj]; exact Classical.choose_spec (hsurj j hj)
  refine ⟨fun j => e (q j), fun i hi => heQ _ (hq i hi).1, fun i hi j hj h => ?_, fun v hv => ?_, fun x y hx hy => ?_⟩
  · have := heinj _ (hq i hi).1 _ (hq j hj).1 h
    rw [← (hq i hi).2, ← (hq j hj).2, this]
  · obtain ⟨i, hi, rfl⟩ := hesurj v hv
    refine ⟨p.getD i 0, hget i hi, ?_⟩
    have h1 := hq _ (hget i hi)
    show e (q (p.getD i 0)) = e i
    rw [hinj _ h1.1 _ hi h1.2]
  · have h1 := hs (q x) (q y) (hq x hx).1 (hq y hy).1
    have h2 := hh (q x) (hq x hx).1 (q y) (hq y hy).1
    rw [(hq x hx).2, (hq y hy).2] at h2
    rw [← h2, ← h1]
    apply Bool.eq_iff_iff.2; rw [gl_true, gl_true]
    exact ⟨fun h => ⟨(hq x hx).1, (hq y hy).1, h.2.2⟩, fun h => ⟨hx, hy, h.2.2⟩⟩

/-- **Bank9** (labelled): a 7-sparse 9-set with ≥ 19 C-edges is a bank9 rep -/
theorem bank9_of (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17)
    (Q : Finset V) (hQ : Q.card = 9) (h19 : 19 ≤ (inK C Q).card) :
    ∃ k < bank9.length, ∃ e : ℕ → V, (∀ i < 9, e i ∈ Q) ∧ (∀ i < 9, ∀ j < 9, e i = e j → i = j) ∧
      (∀ v ∈ Q, ∃ i < 9, e i = v) ∧
      ∀ x y, x < 9 → y < 9 → gl (edgeInducedGraph G C hC.1) e x y = has (bank9.getD k 0) x y := by
  obtain ⟨e, d0, k1, k2, h1, h8, hk1, hk2, heQ, heinj, hesurj, ⟨i, hi, hres⟩⟩ := stage9 G hC8 C hC hsp Q hQ h19
  obtain ⟨k, hk, p, hiso⟩ := can9 d0 k1 k2 h1 h8 hk1 hk2 i hi
  obtain ⟨e', h1', h2', h3', h4'⟩ := relabel _ Q e heQ heinj hesurj _ _ p hres hiso
  exact ⟨k, hk, e', h1', h2', h3', h4'⟩

/-- an SC-cut certificate on the labelled bank graph contradicts C₈-freeness -/
theorem not_sc {G H : SimpleGraph V} (hsc : SC G H) (hfree : ¬ cycleGraph 8 ⊑ G) {e : ℕ → V}
    (hinj : ∀ i < 9, ∀ j < 9, e i = e j → i = j) {T M : ℕ} (hgl : ∀ x y, x < 9 → y < 9 → gl H e x y = has T x y)
    {Am Bm : List Nat} {tA tB : List (Nat × Nat × Nat)} {pA pB : List (List Nat)}
    (h : scOK 9 M Am Bm tA tB pA pB = true) (hM : T = M) : False := by
  subst hM
  refine hfree (scOK_sound hsc hinj (fun x hx y hy hxy => ?_) h)
  rw [← hgl x y hx hy, gl_true] at hxy; exact hxy.2.2

/-- the 13 SC-cut bank9 indices (K4D9B.S9.M0) -/
def sc9 : List ℕ := [10, 26, 75, 143, 153, 158, 165, 171, 176, 299, 301, 307, 320]

/-- **Bank9** (viable): as `bank9_of`, with the rep not an SC-cut leaf -/
theorem bank9_viable (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17)
    (Q : Finset V) (hQ : Q.card = 9) (h19 : 19 ≤ (inK C Q).card) :
    ∃ k < bank9.length, k ∉ sc9 ∧ ∃ e : ℕ → V, (∀ i < 9, e i ∈ Q) ∧ (∀ i < 9, ∀ j < 9, e i = e j → i = j) ∧
      (∀ v ∈ Q, ∃ i < 9, e i = v) ∧
      ∀ x y, x < 9 → y < 9 → gl (edgeInducedGraph G C hC.1) e x y = has (bank9.getD k 0) x y := by
  obtain ⟨k, hk, e, h1, h2, h3, h4⟩ := bank9_of G hC8 C hC hsp Q hQ h19
  refine ⟨k, hk, fun hm => ?_, e, h1, h2, h3, h4⟩
  have hsc := K4D10G.Cell43.sc_of G C hC
  have hfree := K4D10G.Cell43.free_of G hC8
  simp only [sc9, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact not_sc hsc hfree h2 h4 (h := S9.M0.s10) (hM := by decide)
  · exact not_sc hsc hfree h2 h4 (h := S9.M0.s26) (hM := by decide)
  · exact not_sc hsc hfree h2 h4 (h := S9.M0.s75) (hM := by decide)
  · exact not_sc hsc hfree h2 h4 (h := S9.M0.s143) (hM := by decide)
  · exact not_sc hsc hfree h2 h4 (h := S9.M0.s153) (hM := by decide)
  · exact not_sc hsc hfree h2 h4 (h := S9.M0.s158) (hM := by decide)
  · exact not_sc hsc hfree h2 h4 (h := S9.M0.s165) (hM := by decide)
  · exact not_sc hsc hfree h2 h4 (h := S9.M0.s171) (hM := by decide)
  · exact not_sc hsc hfree h2 h4 (h := S9.M0.s176) (hM := by decide)
  · exact not_sc hsc hfree h2 h4 (h := S9.M0.s299) (hM := by decide)
  · exact not_sc hsc hfree h2 h4 (h := S9.M0.s301) (hM := by decide)
  · exact not_sc hsc hfree h2 h4 (h := S9.M0.s307) (hM := by decide)
  · exact not_sc hsc hfree h2 h4 (h := S9.M0.s320) (hM := by decide)

end K4D9B.B9
end
