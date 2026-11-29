from itertools import combinations
def e(a,b):return tuple(sorted((a,b)))
def path(xs):return {e(a,b) for a,b in zip(xs,xs[1:])}
def circle(xs):return path(xs+[xs[0]])
def components(E,n):
    adj=[[] for _ in range(n)]
    for a,b in E:adj[a].append(b);adj[b].append(a)
    assert all(len(x)==2 for x in adj)
    seen=set();count=0
    for x in range(n):
        if x in seen:continue
        count+=1;todo=[x]
        while todo:
            a=todo.pop()
            if a not in seen:
                seen.add(a);todo+=adj[a]
    return count
def swap(E,rect,n):
    out=E.copy()
    for red,blue in rect:
        assert red <= out and not blue & out
        out=(out-red)|blue
    return out,components(out,n)
def test(L,doubled):
    A=list(range(4));B=list(range(4,8));C=list(range(8,8+L));n=L+9;D=[n-1]
    a,b,c,d=A,B,C,D[0]
    if doubled:
        pref=[a[0],b[2],c[0],a[1],b[3],c[2],a[2],b[0],c[4],a[3],b[1],d]
        order=pref+c[1::2]+c[6::2]
        chosen=[
            ({e(a[0],a[1]),e(b[2],b[3])},{e(a[0],b[2]),e(a[1],b[3])}),
            ({e(a[2],a[3]),e(b[0],b[1])},{e(a[2],b[0]),e(a[3],b[1])})]
    else:
        order=[a[0],b[0],a[2],b[3],a[1],b[1],a[3],b[2]]+c[::2]+c[1::2]+[d]
        chosen=[
            ({e(a[0],a[1]),e(b[0],b[1])},{e(a[0],b[0]),e(a[1],b[1])}),
            ({e(a[2],a[3]),e(b[2],b[3])},{e(a[2],b[3]),e(a[3],b[2])})]
    assert len(set(order))==n==len(order)
    blue=circle(order)|circle([x+n for x in order])
    X=[A,B[::-1] if doubled else B,C,D]
    Y=[[x+n for x in P] for P in [A,B,C,D]]
    redOrder=[x for i in range(4) for P in (X[i],Y[i]) for x in P]
    red=circle(redOrder)
    assert red.isdisjoint(blue) and components(red,2*n)==1 and components(blue,2*n)==2
    cut={q for q in red if q[0]<n<=q[1]}
    assert len(cut)==8
    for r,b in chosen:assert r<=red and b<=blue and not r&cut
    individual=[swap(red,[x],2*n)[1] for x in chosen]
    if doubled:
        assert individual==[2,2]
        R,k=swap(red,chosen,2*n);assert k==1 and R!=red and cut<=R
    else:
        assert sorted(individual)==[1,2]
        x=chosen[individual.index(1)];R,k=swap(red,[x],2*n)
        assert k==1 and R!=red and cut<=R
for L in range(6,68,2):test(L,False)
for L in range(10,68,2):test(L,True)
print('31 literal opposite-sign and 29 interlaced-double quartic replays passed')
