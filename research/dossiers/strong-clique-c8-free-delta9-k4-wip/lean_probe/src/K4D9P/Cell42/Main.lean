module

public import K4D9P.Cell43.MainCore9
public import K4D9P.Cell42.Comp
import K4D9P.Cell43.Glue5
import K4D9P.L43.J.K5_10

/-!
K4D9P.Cell42.Main — **the (4,2) cell at Δ = 9** (phase B5; native, Neon review pending). For a C₈-free G with Δ(G) ≤ 9, a
strong clique C and a 4-set U with compHalfSum(H, U) = 2, |C| ≤ 42. Same accounting as (4,3) (`cell43_core9`: need =
37 + |F| − E, cap 6 + d_F): E ≤ 9 is `closeLow`; E ≥ 10 forces |Wset| = 5 (`comp_shape9_2`), hence E = 10 and Q = K₅, which is
the K₅ job of the (4,3) link (`K4D9P.L43.J.K5_10.all`, the two ext4 vectors of PROOF_K4D9 §1.6).
-/

@[expose] public section
namespace K4D9P.Cell43
open SimpleGraph KGen K4D9C K4D10M K4D9P

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem cell42_d9 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) (U : Finset V) (hU : U.card = 4)
    (hT : compHalfSum (edgeInducedGraph G C hC.1) U = 2) : C.card ≤ 42 := by
  let _ : DecidableRel (edgeInducedGraph G C hC.1).Adj := Classical.decRel _
  by_contra hlt
  push Not at hlt
  have hloop : ∀ v, s(v, v) ∉ C := fun v h => G.loopless.irrefl _ (hC.1 _ h)
  set E := (C.filter fun e => ∀ v ∈ e, v ∉ U).card with hEdef
  obtain ⟨uu, uinj, huU, hUu⟩ := label U 4 hU (by decide)
  have hacct := acct G C hC.1 U uu huU hUu
  have hF6 := Fof6_le (pat G uu)
  have H0 : HypJ G (edgeInducedGraph G C hC.1) uu uu 0 [] (Fof6 (pat G uu)) (37 + (Fof6 (pat G uu)).length - E) :=
    ⟨sc_of G C hC, free_of G hC8, hdeg, fun x hx y hy h => uinj x hx y hy h,
      fun a ha => absurd ha (Nat.not_lt_zero _), fun x _ a ha => absurd ha (Nat.not_lt_zero _),
      gU_of G uu, fun a ha => absurd ha (Nat.not_lt_zero _), fun p hp => absurd hp List.not_mem_nil,
      Fdeg_of G uu, by omega⟩
  obtain ⟨r, hr, s, hs, hlr, hFr⟩ := pattern_rep G uu
  obtain ⟨hσ, hσi⟩ := S4_ok s hs
  have RU : ∀ {e : Nat → V} {q : Nat} {cq : List (Nat × Nat)},
      HypJ G (edgeInducedGraph G C hC.1) uu e q cq (Fof6 (pat G uu)) (37 + (Fof6 (pat G uu)).length - E) →
      HypJ G (edgeInducedGraph G C hC.1) (fun x => uu (s.getD x 0)) e q cq (REPS.getD r [])
        (37 + (REPS.getD r []).length - E) :=
    fun H => HypJ.relabelU H (fun x => s.getD x 0) hσ hσi _ hFr (REPS_Fdeg r hr) _ (by rw [hlr])
  by_cases hlow : E ≤ 9
  · exact K4D9P.L43.CloseLow.closeLow r E hr hlow (RU H0)
  have hEc0 : 10 ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card := by rw [← hEdef]; omega
  have hc := avoid_le_choose C U hloop
  rw [← hEdef] at hc
  have ue_of : ∀ (e : Nat → V) (q : Nat), (∀ a < q, e a ∈ Wset C U) → ∀ x < 4, ∀ a < q, uu x ≠ e a :=
    fun e q eW x hx a ha h => wset_notU C U (eW a ha) (h ▸ huU x hx)
  have hW5 : 5 ≤ (Wset C U).card := by
    by_contra h
    have := Nat.choose_le_choose 2 (show (Wset C U).card ≤ 4 by omega)
    have h42 : Nat.choose 4 2 = 6 := by decide
    omega
  have h5 : (Wset C U).card = 5 := le_antisymm (comp_shape9_2 G C hC.1 U hT (by convert hEc0 using 3)) hW5
  obtain ⟨e, einj, eW, We⟩ := label (Wset C U) 5 h5 (by decide)
  have H5 := HypJ.setQ H0 e 5 (cq5Of (qm5Of (edgeInducedGraph G C hC.1) e)) einj (ue_of e 5 eW)
    (fun a ha b hb => cQ_qm5Of a b ha hb) (cq5Of_lt _)
  have hcnt := count_gen C U e 5 10 pr5 pr5_lt pr5_inj9 pr5_cover hloop einj
    (fun v w h hv hw => We v (wset_cover C U v w h hv hw)) (fun a ha => wset_notU C U (eW a ha))
    (qm5Of (edgeInducedGraph G C hC.1) e) (fun p => mem_qm5Of p)
  have h10 : popc 10 (qm5Of (edgeInducedGraph G C hC.1) e) ≤ 10 := by
    rw [popc_cntR]; exact cntR_le _ 10
  have h52 : Nat.choose 5 2 = 10 := by decide
  rw [h5, h52] at hc
  have hE10 : E = 10 := by omega
  have H5' := RU H5
  rw [hE10] at H5'
  exact close5_of (BadQ.relabel (q := 5) (L := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]) (E := 10) K4D9P.L43.J.K5_10.all [0, 1, 2, 3, 4] (by decide +kernel))
    (e := e) r hr H5' (by omega)

end K4D9P.Cell43
end
