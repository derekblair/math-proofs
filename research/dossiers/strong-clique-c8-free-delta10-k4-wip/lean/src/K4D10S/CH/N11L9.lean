module

public import K4D10S.CH.N11L9S0
public import K4D10S.CH.N11L9S1

public section
set_option maxRecDepth 200000
namespace K4D10S.CS.N11L9
open K4D10S.CS
/-- Lemma CH(11) for L = 9: no C8-free graph on 0…10 with min degree ≥ 4 contains the cycle 0,1,…,8. -/
theorem ch (g : Nat → Nat → Bool) (hsym : ∀ a b, g a b = g b a) (hloop : ∀ a, g a a = false)
    (hdeg : ∀ v, v < 11 → 4 ≤ ((List.range 11).filter (g v)).length) (hfree : C8free 11 g)
    (hc : ∀ i, i < 9 → g i ((i + 1) % 9) = true) : False := by
  have hn : 11 ≤ 16 := by decide
  have hI : Inv g (cyc 9) 0 := cyc_inv g hsym 9 (by decide) hc
  have hI' : Inv g 43898086880472395648702192695315324535042 0 := hI
  exact (forb_comb 11 hn g hsym hloop hdeg hfree (A := 43898086880472395648702192695315324535042) (F := 0) [0,2,3,4,5,6,7,8] (by decide) (forb_comb 11 hn g hsym hloop hdeg hfree (A := 43898086880472395648702192695315324535042) (F := 4294967300) [0,7,6,5,4,3,2,1] (by decide) (forb_comb 11 hn g hsym hloop hdeg hfree (A := 43898086880472395648702192695315324535042) (F := 5192296858534827628530500624187524) [1,3,4,5,6,7,8,0] (by decide) (forb_comb 11 hn g hsym hloop hdeg hfree (A := 43898086880472395648702192695315324535042) (F := 5192296858534827629093450578133124) [1,8,7,6,5,4,3,2] (by decide) (forb_comb 11 hn g hsym hloop hdeg hfree (A := 43898086880472395648702192695315324535042) (F := 680569926138735461754378308314131333252) [2,4,5,6,7,8,0,1] (by decide) (forb_comb 11 hn g hsym hloop hdeg hfree (A := 43898086880472395648702192695315324535042) (F := 680569926138735461828165284677689016452) [3,5,6,7,8,0,1,2] (by decide) (forb_comb 11 hn g hsym hloop hdeg hfree (A := 43898086880472395648702192695315324535042) (F := 680569926138745133234731208910341406852) [4,6,7,8,0,1,2,3] (by decide) (forb_comb 11 hn g hsym hloop hdeg hfree (A := 43898086880472395648702192695315324535042) (F := 680569927406395734643552231124455915652) [5,7,8,0,1,2,3,4] (by decide) (forb_comb 11 hn g hsym hloop hdeg hfree (A := 43898086880472395648702192695315324535042) (F := 680736080906023591632575879541353349252) [6,8,0,1,2,3,4,5] (by decide) (split_comb g hsym (A := 43898086880472395648702192695315324535042) (F := 22458807584128494856940221179121770168452) (v := 0) (w := 3) (by decide) (by decide) (chk_sound 11 hn g hsym hloop hdeg hfree s0_t 43898086880472395648702192976790301245706 22458807584128494856940221179121770168452 · s0_ok) (chk_sound 11 hn g hsym hloop hdeg hfree s1_t 43898086880472395648702192695315324535042 22458807584128494856940221460596746879116 · s1_ok))))))))))) hI'
end K4D10S.CS.N11L9
end
