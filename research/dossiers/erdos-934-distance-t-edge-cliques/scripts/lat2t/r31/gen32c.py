# Round 33: gen32c = gen32b plus pinned-supply rows (clique rule at the supplier level). Sound:
# a D-unit at x on branch i comes from an N4-neighbour x' with delta_{x'}(i) > 0, and the clique rule S(x) u S(x') = [6]
# gives S(x') ⊇ M_x := [6] \ S(x). x' sends delta_{x'}(i) units to each of its 6 - m_{x'} N4-neighbours. So for every branch i
# and every missing set M containing i:
#   (PS) sum_{c : M_c = M} n_c D_c(i) <= sum_{c' non-clean, S_{c'} ⊇ M} n_{c'} (6 - m_{c'}) delta_{c'}(i).
# Units landing on x with M_x = M all come from such c', so the bound holds. Summing (PS) over M gives back (Bi).
import sys, time, pickle, itertools
import gen32b
B=range(6)
def ps_rows(types,C,rows,rhs,kind,META):
    Ms=set(tuple(i for i in B if i not in c['S']) for c in C)
    for i in B:
        for M in Ms:
            if i not in M: continue
            r={}
            for ci,c in enumerate(C):
                Mc=tuple(x for x in B if x not in c['S'])
                if Mc==M and c['D'].get(i,0): r[ci]=r.get(ci,0)+c['D'][i]
                if c['t'][0]!=c['t'][2] and set(M)<=set(c['S']):
                    d=max(0,c['f'].get(i,0)-1)*(6-c['m'])
                    if d: r[ci]=r.get(ci,0)-d
            if any(v>0 for v in r.values()): rows.append(r); rhs.append(0); kind.append('ub')
if __name__=='__main__':
    sys.path.insert(0,'../r21')
    from g6_enum import key
    P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); KP={key(p):p for p in P}
    V=pickle.load(open('/var/tmp/e934/r28_verdicts.pkl','rb'))
    sel=[KP[k] for k,v in V.items() if not v and KP[k]['cp2']==KP[k]['cp3']==KP[k]['e']==0]
    if '-233' in sys.argv: sel=[p for p in sel if any(t[:3]==(2,3,3) for t,c in p['types'])]
    idx=[int(x) for x in sys.argv[1:] if x[0]!='-'] or range(len(sel))
    for n in idx:
        p=sel[n]; t=time.time()
        try: st,it,_=gen32b.lp(p,verbose='-v' in sys.argv,extra_rows=ps_rows)
        except AssertionError as e: st,it='too-big',str(e)
        print(n,st,it,'%.0fs'%(time.time()-t),p['n222'],p['types'],flush=True)
