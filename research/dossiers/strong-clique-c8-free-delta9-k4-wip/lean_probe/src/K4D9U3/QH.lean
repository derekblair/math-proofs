module

public import K4D9U3.Count

/-!
K4D9U3.QH — Lemma QH (PROOF §J/§N 2; bridge item B2, LEAN_PLAN rev 17; Δ = 9 port of K4D10G.QH for phase B1; K4D9U3 copy by nu3/mknu.py; native, Neon review pending). Mathlib.
For a vertex t outside Q, S_t = N_Q(t) has no two vertices joined by a 7-vertex path of C[Q] (`St_hamfree_out`).
If x ∈ U has a W-neighbour t (C-edge, t ∉ U ∪ Q), then S = S_{uu x}, T = S_t are Ham-free, S ∪ T covers C[Q], and no
p ∈ S, p' ∈ T, p ≠ p', are joined by a 6-vertex path (else uu x p … p' t is a C8). A certificate `qhCert q cq pw Lf A`
(explicit C[Q]-paths pw, checked edge by edge; the Ham-free list Lf; no path search, no decide over graphs) therefore
empties every NWC, and then n_x ≤ |S_{uu x}| ≤ A.
-/

@[expose] public section
namespace K4D9U3
open SimpleGraph K4D9C3 K4D10M Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj] {uu e : Nat → V} {q : Nat}
  {cq F : List (Nat × Nat)} {m : List Nat}

/-- Bool walk check: consecutive vertices C[Q]-adjacent -/
def wB (cq : List (Nat × Nat)) : Nat → List Nat → Bool
  | _, [] => true
  | c, w :: l => adjQ cq c w && wB cq w l

theorem wB_sound (cq : List (Nat × Nat)) : ∀ (c : Nat) (l : List Nat), wB cq c l = true → walkOK (adjQ cq) c l
  | _, [] => fun _ => trivial
  | c, w :: l => fun h => by
    simp only [wB, Bool.and_eq_true] at h
    exact ⟨h.1, wB_sound cq w l h.2⟩

/-- a certified C[Q]-path (vertex list) -/
def pv (q : Nat) (cq : List (Nat × Nat)) : List Nat → Bool
  | [] => false
  | a :: l => wB cq a l && decide ((a :: l).Nodup) && (a :: l).all fun x => decide (x < q)

def lst : List Nat → Nat
  | [] => 0
  | a :: l => lastOf a l

/-- some certified k-vertex path runs from S to T (distinct ends) -/
def hasP (pw : List (List Nat)) (S T k : Nat) : Bool :=
  pw.any fun w => w.length == k && mem S (w.headD 0) && mem T (lst w) && w.headD 0 != lst w

def coverC (cq : List (Nat × Nat)) (S T : Nat) : Bool := cq.all fun p => mem S p.1 || mem S p.2 || mem T p.1 || mem T p.2

/-- QH certificate: the paths are valid; every mask outside Lf has a 7-path inside it; every pair from Lf either fails
to cover C[Q] or has a 6-path from S to T; masks in Lf have ≤ A vertices -/
def qhCert (q : Nat) (cq : List (Nat × Nat)) (pw : List (List Nat)) (Lf : List Nat) (A : Nat) : Bool :=
  pw.all (pv q cq) && (List.range (2 ^ q)).all (fun S => Lf.contains S || hasP pw S S 7) &&
    Lf.all (fun S => Lf.all fun T => !coverC cq S T || hasP pw S T 6) && Lf.all fun S => decide (popc q S ≤ A)

theorem St_lt (t : V) : St G e q t < 2 ^ q := maskOf_lt _ _

theorem hasP_elim {pw : List (List Nat)} (hv : pw.all (pv q cq) = true) {S T k : Nat} (h : hasP pw S T k = true) :
    ∃ a l, walkOK (adjQ cq) a l ∧ (a :: l).Nodup ∧ (∀ x ∈ a :: l, x < q) ∧ l.length + 1 = k ∧
      mem S a = true ∧ mem T (lastOf a l) = true := by
  obtain ⟨w, hw, hh⟩ := List.any_eq_true.1 h
  have hpv := List.all_eq_true.1 hv w hw
  match w, hpv, hh with
  | a :: l, hpv, hh =>
    simp only [pv, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hpv
    simp only [List.headD_cons, lst, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.length_cons] at hh
    exact ⟨a, l, wB_sound cq a l hpv.1.1, hpv.1.2, fun x hx => hpv.2 x hx, hh.1.1.1, hh.1.1.2, hh.1.2⟩

theorem St_in_Lf (H : Hyp G C uu e q cq F m) {pw : List (List Nat)} {Lf : List Nat} {A : Nat}
    (hc : qhCert q cq pw Lf A = true) {t : V} (htq : ∀ a < q, t ≠ e a) : St G e q t ∈ Lf := by
  simp only [qhCert, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hv, hr⟩, _⟩, _⟩ := hc
  have h := List.all_eq_true.1 hr _ (List.mem_range.2 (St_lt (G := G) (e := e) (q := q) t))
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact List.contains_iff_mem.1 h
  · exfalso
    obtain ⟨a, l, hwalk, hnd, hq, hl, hS, hT⟩ := hasP_elim hv h
    refine c8_qpath_w H a l [t] hwalk hnd hq (by simp; omega) (by simp) (List.nodup_singleton t) trivial ?_ ?_ ?_
    · intro z hz; simp at hz; subst hz
      intro hm; simp only [List.mem_map] at hm
      obtain ⟨x, hx, hxe⟩ := hm
      exact htq x (hq x hx) hxe.symm
    · intro y hy; simp at hy; subst hy; exact ((mem_St t _).1 hT).2.symm
    · intro y hy; simp at hy; subst hy; exact ((mem_St t a).1 hS).2

/-- QH (b): a W-neighbour of uu u contradicts the certificate -/
theorem no_W (H : Hyp G C uu e q cq F m) {pw : List (List Nat)} {Lf : List Nat} {A : Nat}
    (hc : qhCert q cq pw Lf A = true) {u : Nat} (hu : u < 3) {t : V} (ht : t ∈ NWC C uu e q u) : False := by
  have hS := St_in_Lf H hc (H.ue u hu)
  have hT := St_in_Lf H hc (notQ_of_NWC ht)
  simp only [qhCert, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hv, _⟩, hpair⟩, _⟩ := hc
  have hp := List.all_eq_true.1 (List.all_eq_true.1 hpair _ hS) _ hT
  have hcov : coverC cq (St G e q (uu u)) (St G e q t) = true := by
    unfold coverC
    rw [List.all_eq_true]
    intro p hp
    obtain ⟨ha, hb⟩ := H.cqlt p hp
    have hab : C.Adj (e p.1) (e p.2) := (H.cQ p.1 ha p.2 hb).2 (adjQ_of_mem hp)
    rcases H.sc.2 _ _ _ _ (cadj_of_NWC ht) hab with h | h | h | h | h | h | h | h
    · exact absurd h (H.ue u hu p.1 ha)
    · exact absurd h (H.ue u hu p.2 hb)
    · exact absurd h (notQ_of_NWC ht p.1 ha)
    · exact absurd h (notQ_of_NWC ht p.2 hb)
    · simp [(mem_St (uu u) p.1).2 ⟨ha, h⟩]
    · simp [(mem_St (uu u) p.2).2 ⟨hb, h⟩]
    · simp [(mem_St t p.1).2 ⟨ha, h⟩]
    · simp [(mem_St t p.2).2 ⟨hb, h⟩]
  rw [hcov, Bool.not_true, Bool.false_or] at hp
  obtain ⟨a, l, hwalk, hnd, hq, hl, hSa, hTb⟩ := hasP_elim hv hp
  have htu : t ≠ uu u := notU_of_NWC ht u hu
  refine c8_qpath_w H a l [t, uu u] hwalk hnd hq (by simp; omega) (by simp) ?_ ?_ ?_ ?_ ?_
  · simp [htu]
  · exact ⟨(H.sc.1 (cadj_of_NWC ht)).symm, trivial⟩
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    intro hm; simp only [List.mem_map] at hm
    obtain ⟨x, hx, hxe⟩ := hm
    rcases hz with rfl | rfl
    · exact notQ_of_NWC ht x (hq x hx) hxe.symm
    · exact H.ue u hu x (hq x hx) hxe.symm
  · intro y hy; simp at hy; subst hy; exact ((mem_St t _).1 hTb).2.symm
  · intro y hy; simp at hy; subst hy; exact ((mem_St (uu u) a).1 hSa).2

/-- QH: under the certificate, n_u ≤ A, hence m_u ≤ A -/
theorem qh_bound (H : Hyp G C uu e q cq F m) {pw : List (List Nat)} {Lf : List Nat} {A : Nat}
    (hc : qhCert q cq pw Lf A = true) (u : Nat) (hu : u < 3) : m.getD u 0 ≤ A := by
  have hsub : (C.neighborFinset (uu u)) \ Uset uu ⊆
      ((Finset.range q).filter fun a => mem (St G e q (uu u)) a = true).image e := by
    intro z hz
    have hzQ : z ∈ Qset e q := by
      by_contra hn
      exact no_W H hc hu (t := z) (by unfold NWC; exact mem_sdiff.2 ⟨hz, hn⟩)
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hzQ
    have ha' := mem_range.1 ha
    have hadj : G.Adj (uu u) (e a) := H.sc.1 (by simpa using (mem_sdiff.1 hz).1)
    exact mem_image.2 ⟨a, mem_filter.2 ⟨ha, (mem_St (uu u) a).2 ⟨ha', hadj⟩⟩, rfl⟩
  have h1 := card_le_card hsub
  have h2 := card_image_le (s := (Finset.range q).filter fun a => mem (St G e q (uu u)) a = true) (f := e)
  have h3 : ((Finset.range q).filter fun a => mem (St G e q (uu u)) a = true).card = popc q (St G e q (uu u)) := by
    rw [popc_sum, card_filter]
  have hS := St_in_Lf H hc (H.ue u hu)
  simp only [qhCert, Bool.and_eq_true] at hc
  have h4 : popc q (St G e q (uu u)) ≤ A := of_decide_eq_true (List.all_eq_true.1 hc.2 _ hS)
  have := H.nbig u hu
  omega

theorem qh_closed (H : Hyp G C uu e q cq F m) {pw : List (List Nat)} {Lf : List Nat} {A : Nat}
    (hc : qhCert q cq pw Lf A = true)
    (hm : ((List.range 3).any fun u => decide (A < m.getD u 0)) = true) : False := by
  obtain ⟨u, hu, h⟩ := List.any_eq_true.1 hm
  have := qh_bound H hc u (List.mem_range.1 hu)
  simp only [decide_eq_true_eq] at h
  omega

end K4D9U3
end
