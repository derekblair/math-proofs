import sys
def allmod(n,Ds,E,path,Dlo=4):
    Dm=Ds[-1]
    s='module\n\npublic import K4D9B.DL.Bridge\npublic import Mathlib.Tactic.IntervalCases\n'+''.join('import K4D9B.DL.N%dD%d\n'%(n,D) for D in Ds)
    s+='\n/-! K4D9B.DL.All%d — **DeltaLe3 for %d vertices** (B3 item 5; native, Neon review pending): the trees N%dD4..N%dD%d and the bridge `dl_false`. -/\n\n@[expose] public section\nnamespace K4D9B.DL\nopen SimpleGraph KGen K4D10F\n\nvariable {V : Type*} [Fintype V] [DecidableEq V]\n\n'%(n,n,n,n,Dm)
    s+="theorem refs%d : ∀ D, %d ≤ D → D ≤ %d → Ref %d D %d (starL (List.range' 1 D)) (starL (List.range' (D + 1) (%d - 1 - D))) := by\n  intro D h4 hD\n  interval_cases D\n"%(n,Dlo,Dm,n,E,n)
    for D in Ds: s+="  · exact K4D9B.DL.N%dD%d.top'\n"%(n,D)
    if E==0:
        s+='''
open Classical in
/-- **DeltaLe3(%d)**: some vertex of `Q` has at most 3 `C`-neighbours in `Q` -/
theorem deltaLe3_%d (G : SimpleGraph V) (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) (Q : Finset V) (hQ : Q.card = %d) :
    ∃ v ∈ Q, (Q.filter ((edgeInducedGraph G C hC.1).Adj v)).card ≤ 3 := by
  by_contra h
  push_neg at h
  exact dl_false %d (by decide) (by decide) G hC8 C hC hsp Q hQ 0 (Nat.zero_le _) 4 (by decide) %d
    (fun v hv => by have := cdeg_le_card G C hC Q v hv; omega) (fun D _ h4 hD _ => refs%d D h4 hD) (fun v hv => h v hv)
'''%(n,n,n,n,Dm,n)
    else:
        s+='''
open Classical in
/-- **DeltaLe3(%d)** (with `e(C[Q]) ≥ %d` and `Δ(G) ≤ %d`): some vertex of `Q` has at most 3 `C`-neighbours in `Q` -/
theorem deltaLe3_%d (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ %d) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) (Q : Finset V) (hQ : Q.card = %d) (hE : %d ≤ (inK C Q).card) :
    ∃ v ∈ Q, (Q.filter ((edgeInducedGraph G C hC.1).Adj v)).card ≤ 3 := by
  by_contra h
  push_neg at h
  exact dl_false %d (by decide) (by decide) G hC8 C hC hsp Q hQ %d hE %d (by decide) %d
    (fun v _ => (cdeg_le_degree G C hC Q v).trans (hdeg v)) (fun D _ h4 hD _ => refs%d D h4 hD) (fun v hv => h v hv)
'''%(n,E,Dm,n,Dm,n,E,n,E,Dlo,Dm,n)
    s+='\nend K4D9B.DL\nend\n'
    open(path,'w').write(s)
n=int(sys.argv[1]); E=int(sys.argv[2]); Dlo=int(sys.argv[5]) if len(sys.argv)>5 else 4
Ds=list(range(Dlo,int(sys.argv[3])+1))
allmod(n,Ds,E,sys.argv[4],Dlo)
