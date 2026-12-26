import Init.Omega
namespace Erdos151HighEdge

theorem r56Slack (kept lost support combined bonus : Nat)
    (hs : support = kept+lost) (hm : 21≤support) (hl : lost≤8)
    (hc : 1132≤combined) (hu : combined+7*kept+bonus≤1232)
    (hb : 8≤bonus) : kept=13 ∧ lost=8 ∧ support=21 ∧ bonus≤9 := by omega

theorem crossing (kept penalty cross : Nat)
    (hk : kept=13) (hp : penalty≤9)
    (hc : cross≤kept+penalty) : cross≤22 := by omega

theorem saturatedCut (inside cut sumDeg : Nat)
    (hinside : inside≤21) (hcut : cut≤22) (hs : sumDeg=2*inside+cut)
    (hmin : 64≤sumDeg) : inside=21 ∧ cut=22 := by omega

theorem inactiveFifth (combined kept : Nat)
    (hk : 13≤kept) (hc : 1132≤combined)
    (hu : combined+7*kept+8+2≤1232) : False := by omega

theorem supportCut (kept lost support : Nat)
    (hs : support=kept+lost) (hl : lost≤16) (hk : kept≤11) : support≤27 := by omega

theorem fortyOneNonneighbors (d : Nat) (hd : d≤6) :
    41 ≤ 48 - 1 - d := by omega

theorem finalVertex (ambient core lost q lone red blue : Nat)
    (hA : ambient≤12) (hF : core≥8) (hL : lost≥3)
    (hQ : q+lost≤ambient) (hN : core+lone≤ambient)
    (hSum : red+blue=q+lone) (hR : red≥7) (hB : blue≥7) : False := by omega

theorem r56SlackTwoProtected (kept lost support combined bonus : Nat)
    (hs : support = kept+lost) (hm : 21≤support) (hl : lost≤8)
    (hc : 1132≤combined) (hu : combined+7*kept+bonus≤1232)
    (hb : 4≤bonus) : kept=13 ∧ lost=8 ∧ support=21 ∧ bonus≤9 := by omega

theorem mantelCut (inside cut total : Nat)
    (hi : inside≤19) (hc : cut≤22) (hs : total=2*inside+cut)
    (hm : 64≤total) : False := by omega

#print axioms r56Slack
#print axioms crossing
#print axioms saturatedCut
#print axioms inactiveFifth
#print axioms supportCut
#print axioms fortyOneNonneighbors
#print axioms finalVertex
#print axioms r56SlackTwoProtected
#print axioms mantelCut
end Erdos151HighEdge
