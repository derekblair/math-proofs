from frugal_check import forest_instance,supports,brute

def cycle(k):
    assert k>=4 and k%2==0
    term=[(k+2*i,k+2*i+1) for i in range(k)]
    arcs=[]
    for i,(s,t) in enumerate(term):
        w=i;p=(i-1)%k
        if i%2==0:
            arcs.extend([(s,w,1),(w,p,3),(p,t,1),(w,t,4),(s,(i+1)%k,2)])
        else:
            arcs.extend([(s,p,1),(p,w,3),(w,t,1),(s,w,4)])
    return 3*k,arcs,term

for k in [4,6,8,12,20,36]:
    n,a,t=cycle(k)
    V,E,P=supports(n,a,t)
    start=tuple(s if i%2==0 else v for i,(s,v) in enumerate(t))
    for i in range(k):
        assert V[i]=={i,(i-1)%k,*t[i]}
        u,j=i,(i+1)%k
        p,q=(u,j) if u%2==0 else (j,u)
        lvl=lambda v:P[p][v]-P[q][v]
        assert lvl(i)>lvl(j) and lvl(i)>lvl(start[j])
    if k<=12: assert forest_instance(n,a,t,True)[0]
    if k<=8: assert brute(n,a,t)
print("6 successful cycle witnesses, all strict-block checks pass")
