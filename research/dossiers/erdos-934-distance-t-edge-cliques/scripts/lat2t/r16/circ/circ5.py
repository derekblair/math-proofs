# Exhaustive over 5-regular circulants C_n(±s1,±s2,n/2), even n in [NMIN,NMAX]:
# max over the 3 edge orbits of |N_4(e)| = #edges with an endpoint within distance 3 of e.
# A t=4 clique in L(G)^4 with >625 edges needs every member e to have |N_4(e)|>=626 and n>=251.
import sys
NMIN,NMAX=int(sys.argv[1]),int(sys.argv[2])
best=(0,None)
hits=[]
cnt=0
for n in range(NMIN,NMAX+1,2):
    h=n//2
    for s1 in range(1,h):
        for s2 in range(s1+1,h):
            gens=(s1,n-s1,s2,n-s2,h)
            cnt+=1
            for g in (s1,s2,h):
                # ball radius 3 around {0,g}
                frontier={0,g%n}; seen=set(frontier)
                for _ in range(3):
                    nf=set()
                    for v in frontier:
                        for d in gens:
                            w=(v+d)%n
                            if w not in seen: seen.add(w); nf.add(w)
                    frontier=nf
                # edges incident to seen: sum deg = 5|seen| counts internal twice
                internal2=0; out=0
                for v in seen:
                    for d in gens:
                        if (v+d)%n in seen: internal2+=1
                        else: out+=1
                ne=internal2//2+out
                if ne>best[0]: best=(ne,(n,s1,s2,g))
                if ne>=626: hits.append((n,s1,s2,g,ne))
print("graphs",cnt,"best",best,"hits",len(hits),hits[:10])
