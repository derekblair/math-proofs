# Round 43: universal per-root type exclusions from Lemma 43.1 (R9) applied to a single N4 vertex x.
# x has m N3-parents y_1..y_m with p_i in {1,2,3} (at most two p=2 and no p=3, or one p=3 and no p=2: roster cap at v), parent
# branch sets A_i (|A_i| = p_i).  f_x(t) = #{i : t in A_i}, w = sum p_i, k = |union A_i|.  R9 at every branch t:
#   sum_{i: p_i >= 2, t in A_i} (p_i - 1) + (f_x(t) - 1)^+ <= 2      (only x's own parents counted: a necessary condition).
# A (k,m,w) with no admissible parent configuration is impossible at every root; by Lemma 24.1 (pointwise: x has type
# (m,k,w) seen from v iff v has type (k,m,w) seen from x) its transpose (m,k,w) is impossible at every root too.
import itertools, pickle, sys
B=range(6)
def feasible_kmw():
    ok=set()
    for m in range(1,7):
        for nb2,nb3 in [(0,0),(1,0),(2,0),(0,1)]:
            if nb2+nb3>m: continue
            big=[2]*nb2+[3]*nb3; n1=m-len(big)
            for As in itertools.product(*[list(itertools.combinations(B,p)) for p in big]):
                if len(set(As))<len(As): continue
                for ones in itertools.combinations_with_replacement(B,n1):
                    sets=list(As)+[(t,) for t in ones]
                    f=[sum(1 for S in sets if t in S) for t in B]
                    good=all(sum(len(S)-1 for S in As if t in S)+max(0,f[t]-1)<=2 for t in B)
                    if good: ok.add((len(set().union(*map(set,sets))),m,sum(len(S) for S in sets)))
    return ok
OK=feasible_kmw()
if __name__=="__main__":
    P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb'))
    seen=set()
    for q in P:
        for t,c in q['types']: seen.add(tuple(t[:3]))
    bad=sorted(t for t in seen if t not in OK)
    badT=sorted(t for t in seen if (t[1],t[0],t[2]) not in OK and t in OK)
    print('roster (k,m,w) types',len(seen),'R9-impossible:',bad)
    print('impossible by transpose only:',badT)
    X=set(bad)|set(badT)
    kill=[i for i,q in enumerate(P) if any(tuple(t[:3]) in X for t,c in q['types'])]
    print('roster profiles containing an impossible type:',len(kill),'of',len(P))
    pickle.dump(dict(types=sorted(X),kill=kill),open('/var/tmp/e934/r43_typex.pkl','wb'))
