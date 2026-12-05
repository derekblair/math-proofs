import sys
n=int(sys.argv[1]); E=int(sys.argv[2]); Dm=int(sys.argv[3]); path=sys.argv[4]; Dlo=int(sys.argv[5]); L=int(sys.argv[6])
Ds=list(range(Dlo,Dm+1))
s='module\n\npublic import K4D9B.DL.BridgeL\npublic import Mathlib.Tactic.IntervalCases\n'+''.join('import K4D9B.DL.N%dD%d\n'%(n,D) for D in Ds)
s+='\n/-! K4D9B.DL.All%d — **DeltaLe(%d) for %d vertices** (B3 item 7; native, Neon review pending): the trees N%dD%d..N%dD%d (min-degree threshold %d, e ≥ %d) and the bridge `dlL_false`. -/\n\n@[expose] public section\nnamespace K4D9B.DL\nopen SimpleGraph KGen K4D10F\n\nvariable {V : Type*} [Fintype V] [DecidableEq V]\n\n'%(n,L-1,n,n,Dlo,n,Dm,L,E)
s+="theorem refs%d : ∀ D, %d ≤ D → D ≤ %d → RefL %d %d D %d (starL (List.range' 1 D)) (starL (List.range' (D + 1) (%d - 1 - D))) := by\n  intro D h4 hD\n  interval_cases D\n"%(n,Dlo,Dm,n,L,E,n)
for D in Ds: s+="  · exact K4D9B.DL.N%dD%d.top'\n"%(n,D)
s+='''
open Classical in
/-- **DeltaLe(%d) on %d vertices** (with `e(C[Q]) ≥ %d` and `Δ(G) ≤ %d`): some vertex of `Q` has at most %d `C`-neighbours in `Q` -/
theorem deltaLe_%d (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ %d) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) (Q : Finset V) (hQ : Q.card = %d) (hE : %d ≤ (inK C Q).card) :
    ∃ v ∈ Q, (Q.filter ((edgeInducedGraph G C hC.1).Adj v)).card ≤ %d := by
  by_contra h
  push_neg at h
  exact dlL_false %d %d (by decide) (by decide) (by decide) G hC8 C hC hsp Q hQ %d hE %d (by decide) %d
    (fun v _ => (cdeg_le_degree G C hC Q v).trans (hdeg v)) (fun D _ h4 hD _ => refs%d D h4 hD) (fun v hv => h v hv)
'''%(L-1,n,E,Dm,L-1,n,Dm,n,E,L-1,n,L,E,Dlo,Dm,n)
s+='\nend K4D9B.DL\nend\n'
open(path,'w').write(s)
