from fractions import Fraction as F
from itertools import combinations
from random import Random

def add(adj,u,v,d):
    assert u!=v
    a,b=adj.setdefault(u,{}),adj.setdefault(v,{})
    old=a.get(v,0); now=old+d
    if now:
        a[v]=b[u]=now
    elif old:
        del a[v];del b[u]

def new_state(initial):
    adj={}
    for (u,v),x in initial.items(): add(adj,u,v,x)
    return adj

def nthroot_up(a,k):
    lo,hi=0,1
    while hi**k<a: hi*=2
    while lo+1<hi:
        mid=(lo+hi)//2
        if mid**k<a:lo=mid
        else:hi=mid
    return hi

def score(x):
    return nthroot_up(x**18,13)

def profile(initial,events):
    t=len(events)
    P=1<<max(0,(t-1).bit_length())
    a=new_state(initial)
    degree_mass={}
    last={}
    for i,(u,v,d) in enumerate(events):
        width=P
        while width:
            start=(i//width)*width
            key=start,width
            for x in (u,v):
                if last.get(x,-1)<start:
                    degree_mass[key]=degree_mass.get(key,0)+len(a.get(x,{}))
            width//=2
        last[u]=last[v]=i
        add(a,u,v,d)
    return P,degree_mass

def schedule(t,P,mass):
    def dp(start,width):
        if start>=t:return 0,[]
        end=min(t,start+width)
        whole=score(end-start+mass[start,width])
        if width==1:return whole,[(start,end)]
        l,lx=dp(start,width//2);r,rx=dp(start+width//2,width//2)
        return (whole,[(start,end)]) if whole<=l+r else (l+r,lx+rx)
    return dp(0,P)

def dot_delta(a,u,v,d):
    return d*sum(x*a.get(v,{}).get(w,0) for w,x in a.get(u,{}).items())

def exact_replay(initial,events,blocks):
    a=new_state(initial)
    out=[]
    local_masses=[]
    for lo,hi in blocks:
        touch={x for u,v,d in events[lo:hi] for x in (u,v)}
        b={}
        seen=set()
        for u in touch:
            for v,x in a.get(u,{}).items():
                key=frozenset((u,v))
                if key not in seen:
                    seen.add(key);add(b,u,v,x)
        local_masses.append(len(seen))
        for u,v,d in events[lo:hi]:
            out.append(dot_delta(b,u,v,d))
            add(b,u,v,d);add(a,u,v,d)
    return out,local_masses

def literal(initial,events):
    a=new_state(initial)
    vertices=set(a)|{x for u,v,d in events for x in (u,v)}
    def count():
        return sum(a.get(u,{}).get(v,0)*a.get(v,{}).get(w,0)*a.get(w,{}).get(u,0)
                   for u,v,w in combinations(vertices,3))
    out=[]
    last=count()
    for u,v,d in events:
        add(a,u,v,d)
        now=count()
        out.append(now-last)
        last=now
    return out

def check_masses(initial,events,P,mass):
    for width in [1<<i for i in range(P.bit_length())]:
        a=new_state(initial)
        for i,(u,v,d) in enumerate(events):
            if i%width==0:
                touch={x for j,k,_ in events[i:i+width] for x in (j,k)}
                assert mass[i,width]==sum(len(a.get(x,{})) for x in touch)
            add(a,u,v,d)

def random_cases():
    rng=Random(7137271)
    for _ in range(240):
        n=rng.randrange(2,10); pairs=list(combinations(range(n),2))
        initial={e:F(rng.randint(-3,3),rng.randint(1,5)) for e in pairs if rng.randrange(3)==0}
        events=[(*rng.choice(pairs),F(rng.randint(-3,3),rng.randint(1,5)))
                for _ in range(rng.randrange(0,47))]
        if len(events)>=2:
            u,v,d=events[0]
            events[1]=(u,v,-d)
        P,mass=profile(initial,events)
        check_masses(initial,events,P,mass)
        cost,blocks=schedule(len(events),P,mass)
        out,_=exact_replay(initial,events,blocks)
        assert out==literal(initial,events)

def phase():
    # Six connected regions, all live at once, with one phase per region.
    n,d=6,5
    initial={(g*d+i,g*d+j):F(1) for g in range(n) for i,j in combinations(range(d),2)}
    initial.update({(g*d,(g+1)*d):F(-2) for g in range(n-1)})
    events=[(g*d+i,g*d+j,F(-1 if k%2==0 else 1))
            for g in range(n) for k in range(4) for i,j in combinations(range(d),2)]
    P,mass=profile(initial,events)
    whole=score(len(events)+mass[0,P])
    best,blocks=schedule(len(events),P,mass)
    assert best<whole and len(blocks)>1
    out,locals_=exact_replay(initial,events,blocks)
    assert out==literal(initial,events)
    assert min(locals_)<len(initial)

def hostile():
    # Balanced cyclic three-shore masked workload, base old U–W never edited.
    N,D=44,12;h=D//2
    initial={(u,N+(u+j)%N):F(1) for u in range(N) for j in range(D)}
    initial.update({(N+(v+j)%N,2*N+v):F(-1) for v in range(N) for j in range(D)})
    events=[(u,2*N+(u+j)%N,F(1)) for j in range(h) for u in range(N)]
    P,mass=profile(initial,events)
    bcost,blocks=schedule(len(events),P,mass)
    assert bcost>=len(events)*D
    out,ls=exact_replay(initial,events,blocks)
    assert out==[-(D-j) for j in range(h) for _ in range(N)]
    for (lo,hi),p in zip(blocks,ls):
        assert p>=min(hi-lo,N)*D

if __name__=='__main__':
    random_cases();phase();hostile()
    print('PASS 240 exact signed profiles and prefix replays; positive phase separation; adversarial cost instance')
