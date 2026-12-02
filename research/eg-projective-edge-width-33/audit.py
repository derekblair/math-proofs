from fractions import Fraction
from rotations import FACES, CHOICES, run
from collections import defaultdict

def graph_edges(faces):
    return {tuple(sorted((a,b))) for f in faces for a,b in zip(f,f[1:]+f[:1])}

def route_checks():
    # All reduced edges are explicit edges of both primary Figure 3 types.
    reduced = graph_edges([tuple(range(6))]) - {(0,5)}
    reduced |= {tuple(sorted(e)) for e in CHOICES}
    assert reduced <= graph_edges(FACES)
    paths=[(0,6,10,7,1,2,3,4,8,14,9,5),(0,1,7,2,3,8,4,5)]
    for p,inc in zip(paths,[6,2]):
        assert p[0]==0 and p[-1]==5 and len(set(p))==len(p)
        assert [v for v in p if v<6]==sorted(v for v in p if v<6)
        assert len(p)-1==5+inc
        assert {tuple(sorted(e)) for e in zip(p,p[1:])} <= reduced
    assert all(tuple(sorted(e))!=(6,10) for e in zip(paths[1],paths[1][1:]))
    print('two simple routes with increments 6 and 2; increment-2 route avoids (6,10)')
    print('combined increment 10*6+2 = 62')

def packing():
    # Normalized charge deficit against 17/18, scaled by 36.
    rates=[Fraction(1,3),Fraction(3,4),Fraction(8,9),Fraction(5,6),
           Fraction(13,15),Fraction(17,18),Fraction(8,9),Fraction(8,9)]
    table={s:int(36*s*(Fraction(17,18)-v)) for s,v in enumerate(rates,1)}
    assert tuple(table.values())==(22,14,6,16,14,0,14,16)
    vals=[0]
    for k in range(1,73):
        vals.append(min(vals[k-s]+d for s,d in table.items() if s<=k))
    for k in range(64,72):
        print('charge',k,vals[k],144-2*k)
    assert all(vals[k]>=144-2*k for k in range(64,72) if k!=66)
    # Item 5.4(29) costs 6, and every other size-6 nonexceptional type
    # costs at least 12 (pessimistic 8/9 rate).
    options=list(table.items())+[(6,6),(6,12)]
    def pack(k,allow,i=0):
        if not k:
            yield ()
        for j in range(i,len(options)):
            s,d=options[j]
            if k>=s and allow>=d:
                for p in pack(k-s,allow-d,j):
                    yield ((s,d),)+p
    assert list(pack(66,11))==[((6,0),)*11,((6,0),)*10+((6,6),)]
    print('66 positive: eleven type-30 blocks or ten type-30 and one type-29')

if __name__=='__main__':
    packing()
    route_checks()
    expected={
        35:{},
        34:{'distance':292,'possible':38,'rim':38},
        33:{'distance':3264,'possible':114,'rim':114},
    }
    for e in [35,34,33]:
        obs=run(e,True)
        print('rotations',e,tuple(sorted(obs.items())))
        assert dict(obs)==expected[e]
