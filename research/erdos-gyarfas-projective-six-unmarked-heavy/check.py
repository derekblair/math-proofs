from math import comb

TARGETS = (4,8,16)
def lifts(d, j):
    return tuple(k for k in TARGETS if 2*d-j <= k <= 3*d-2*j)
def allowed(d):
    return [j for j in range(d+1) if not lifts(d,j)]
A = [allowed(d) for d in range(3,9)]
assert A == [[1,3],[3],[0,1,4,5],[2,3,6],[3,4,5,7],[5,6,7]]
assert all(lifts(d,j) for d,j in
           [(5,3),(6,4),(6,5),(7,6),(7,2),(8,3),(8,4),(9,5),(6,1)]
           + [(9,j) for j in range(2,5)]
           + [(8,j) for j in range(5)])
def port_palette(d, f):
    return [j for j in allowed(d) if j-f<=d-j and (j<=f or not lifts(d+1,j))]
for f in range(3):
    assert not port_palette(4, f)
    assert port_palette(5, f)==list(range(min(f,1)+1))
    assert not port_palette(7,f) and not port_palette(8,f)
assert [port_palette(d, 2) for d in (9,10)] == [[0,1],[0,1,2,3]]
def candidate_counts(T, f):
    candidates = []
    for B in range(3 if f==2 else 1):
        for I in range(1 if B else 2*f+1):
            for J in range(B+1):
                for m in range(max(0,(8*T-20+2*I+2*B)//7+1)):
                    if 3*T-2*(I+J) > 2*comb(m,2):continue
                    if m<=2 and I+J<2*T-2:continue
                    candidates.append((B,I,J,m))
    return candidates
tests = [(T,f) for T in (4,5,6) for f in range(7-T)]+[(6,1)]
for T,f in tests:
    assert not candidate_counts(T,f)
print("face U palettes", A)
print("exact f<=2 long port palettes at d=9,10:", [port_palette(d,2) for d in (9,10)])
print("forbidden triangle-heavy parameter pairs", tests)
print("u<=6, T>=4: no surviving profile")
