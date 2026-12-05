module

public import K4D9P.QH
public import K4D9P.UCyc
public import K4D9P.Sound

/-!
K4D9P.Box — vector reduction for one (4,3) job (PROOF §J/§N; bridge item B3, LEAN_PLAN rev 17; Δ = 9 port of K4D10G.Box for phase B1; native, Neon review
pending). Mathlib.
`HypJ G C uu e q cq F need`: the job setting (Hyp without m) plus `need ≤ Σ_x n_x`, n_x = |N^C(uu x) \ U|.
`dom_box`: n ≤ cap with Σ n ≥ need dominates a box vector m (m ≤ cap, Σ m = need).
`job_core`: if every box vector is U-cycle closed (closesU) or in the residual R (`classOK`, per (F, need)) and each
vector of R is refuted, HypJ is impossible; `job_qh` (Lemma QH certificate, max m > A on R) and `job_bad` (R ⊆ bad,
each check43-closed) are the two instances.
-/

@[expose] public section
namespace K4D9P
open SimpleGraph K4D9C K4D10M Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj] {uu e : Nat → V} {q : Nat}
  {cq F : List (Nat × Nat)} {m : List Nat}

def boxVecs (c0 c1 c2 c3 need : Nat) : List (List Nat) :=
  (List.range (c0 + 1)).flatMap fun a => (List.range (c1 + 1)).flatMap fun b => (List.range (c2 + 1)).filterMap fun d =>
    if a + b + d ≤ need ∧ need - (a + b + d) ≤ c3 then some [a, b, d, need - (a + b + d)] else none

theorem dom_box (n0 n1 n2 n3 c0 c1 c2 c3 need : Nat) (h0 : n0 ≤ c0) (h1 : n1 ≤ c1) (h2 : n2 ≤ c2) (h3 : n3 ≤ c3)
    (hs : need ≤ n0 + n1 + n2 + n3) : ∃ m ∈ boxVecs c0 c1 c2 c3 need,
      m.getD 0 0 ≤ n0 ∧ m.getD 1 0 ≤ n1 ∧ m.getD 2 0 ≤ n2 ∧ m.getD 3 0 ≤ n3 := by
  refine ⟨[min n0 need, min n1 (need - min n0 need), min n2 (need - min n0 need - min n1 (need - min n0 need)),
    need - (min n0 need + min n1 (need - min n0 need) + min n2 (need - min n0 need - min n1 (need - min n0 need)))],
    ?_, ?_⟩
  · simp only [boxVecs, List.mem_flatMap, List.mem_range, List.mem_filterMap]
    refine ⟨min n0 need, by omega, min n1 (need - min n0 need), by omega,
      min n2 (need - min n0 need - min n1 (need - min n0 need)), by omega, ?_⟩
    rw [if_pos (by omega)]
  · simp only [List.getD_cons_zero, List.getD_cons_succ]
    omega

def nC (C : SimpleGraph V) [DecidableRel C.Adj] (uu : Nat → V) (x : Nat) : Nat := ((C.neighborFinset (uu x)) \ Uset uu).card

structure HypJ (G C : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel C.Adj] (uu e : Nat → V) (q : Nat)
    (cq F : List (Nat × Nat)) (need : Nat) : Prop where
  sc : SC G C
  free : ¬ cycleGraph 8 ⊑ G
  deg : ∀ v, G.degree v ≤ 9
  uinj : ∀ x < 4, ∀ y < 4, uu x = uu y → x = y
  einj : ∀ a < q, ∀ b < q, e a = e b → a = b
  ue : ∀ x < 4, ∀ a < q, uu x ≠ e a
  gU : ∀ x < 4, ∀ y < 4, x ≠ y → (G.Adj (uu x) (uu y) ↔ isF F x y = false)
  cQ : ∀ a < q, ∀ b < q, (C.Adj (e a) (e b) ↔ adjQ cq a b = true)
  cqlt : ∀ p ∈ cq, p.1 < q ∧ p.2 < q
  Fdeg : ∀ v < 4, dF F v = ((List.range 4).filter fun w => w != v && isF F v w).length
  big : need ≤ nC C uu 0 + nC C uu 1 + nC C uu 2 + nC C uu 3

theorem HypJ.toHyp {need : Nat} (H : HypJ G C uu e q cq F need) (m : List Nat)
    (hm : ∀ x < 4, m.getD x 0 ≤ nC C uu x) : Hyp G C uu e q cq F m :=
  ⟨H.sc, H.free, H.deg, H.uinj, H.einj, H.ue, H.gU, H.cQ, H.cqlt, H.Fdeg, hm⟩

theorem HypJ.ncap {need : Nat} (H : HypJ G C uu e q cq F need) (x : Nat) (hx : x < 4) : nC C uu x ≤ capU F x := by
  have h := NO_cap (H.toHyp [] (fun _ _ => by simp)).toU x hx
  refine le_trans (card_le_card ?_) h
  intro z hz
  rw [mem_sdiff, mem_neighborFinset] at hz
  unfold NO
  rw [mem_sdiff, mem_neighborFinset]
  exact ⟨H.sc.1 hz.1, hz.2⟩

def classOK (F : List (Nat × Nat)) (need : Nat) (R : List (List Nat)) : Bool :=
  (boxVecs (capU F 0) (capU F 1) (capU F 2) (capU F 3) need).all fun m => closesU F m || R.contains m

/-- one job, from the per-(F, need) class certificate and a refutation of each residual vector -/
theorem job_core {need : Nat} (H : HypJ G C uu e q cq F need) (v0 : V) {R : List (List Nat)}
    (hc : classOK F need R = true) (hR : ∀ m ∈ R, ¬ Hyp G C uu e q cq F m) : False := by
  obtain ⟨m, hmB, h0, h1, h2, h3⟩ := dom_box _ _ _ _ _ _ _ _ need (H.ncap 0 (by omega)) (H.ncap 1 (by omega))
    (H.ncap 2 (by omega)) (H.ncap 3 (by omega)) H.big
  have hm : ∀ x < 4, m.getD x 0 ≤ nC C uu x := by
    intro x hx
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl <;> assumption
  have HH := H.toHyp m hm
  have hcm := List.all_eq_true.1 hc m hmB
  rw [Bool.or_eq_true] at hcm
  rcases hcm with hU | hR'
  · exact closesU_sound HH.toU v0 hU
  · exact hR m (List.contains_iff_mem.1 hR') HH

/-- a QH-closed job: Lemma QH certificate and every residual vector has a coordinate > A -/
theorem job_qh {need : Nat} (H : HypJ G C uu e q cq F need) (v0 : V) {R : List (List Nat)}
    (hc : classOK F need R = true) {pw : List (List Nat)} {Lf : List Nat} {A : Nat}
    (hcert : qhCert q cq pw Lf A = true)
    (hall : (R.all fun m => (List.range 4).any fun u => decide (A < m.getD u 0)) = true) : False :=
  job_core H v0 hc fun m hm HH => qh_closed HH hcert (List.all_eq_true.1 hall m hm)

/-- a check43 job: every residual vector is in `bad`, each closed by a gen43 certificate -/
theorem job_bad {need : Nat} (H : HypJ G C uu e q cq F need) (v0 : V) {R bad : List (List Nat)}
    (hc : classOK F need R = true) (hb : (R.all fun m => bad.contains m) = true)
    (hbad : ∀ m ∈ bad, check43 q cq F m = false) : False :=
  job_core H v0 hc fun m hm => not_hyp_of_closed (hbad m (List.contains_iff_mem.1 (List.all_eq_true.1 hb m hm)))

end K4D9P
end
