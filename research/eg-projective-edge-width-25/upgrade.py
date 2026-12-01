from collections import defaultdict, deque
from profile import C, Q, ignore, refine, profiles
from rots66 import FACES

def exact_premium():
    answer={}
    for i,both in [(29,False),(30,True)]:
        g=defaultdict(set)
        for face in FACES+([(6,10,11)] if both else []):
            for a,b in zip(face,face[1:]+face[:1]):
                g[a].add(b)
                g[b].add(a)
        d={j:0 for j in range(6)}
        work=deque(d)
        while work:
            a=work.popleft()
            for b in g[a]-d.keys():
                d[b]=d[a]+1
                work.append(b)
        assert max(d.values())==3
        def ext(p):
            if p[-1]==5:
                yield len(p)-6
            else:
                for x in g[p[-1]]-set(p):
                    yield from ext(p+(x,))
        e=sorted(set(ext((0,))))
        assert e==list(range(9+both))
        answer[i]=max(e)
        print(i,'radius',max(d.values()),'increments',e)
    return answer

def abstract(use_premium=False):
    premium=exact_premium() if use_premium else {}
    return {(1,22,0)}|{(len(w)+1,int(36*(Q(17,18)*(len(w)+1)-r)),
            premium.get(i,0 if i in ignore else max(profiles(refine.get(i,w)))))
            for i,(w,r) in enumerate(C,1)}

def lower_bound():
    p=abstract(True)
    for n in [33,34,35]:
        cap=143-2*n
        dp={(0,b):0 for b in range(cap+1)}
        for j in range(1,n+1):
            for b in range(cap+1):
                x=[dp[j-s,b-d]+m for s,d,m in p if (j-s,b-d) in dp]
                if x:
                    dp[j,b]=min(x)
        minimum=dp[n,cap]
        assert minimum>=64-n and minimum>10 and n//2+6<25
        print(n,'upgraded profile min',minimum,'target',64-n)

def cyclic():
    p=abstract()
    p=sorted(a for a in p if not any(a[0]==b[0] and a[1]>=b[1] and a[2]>=b[2]
               and a!=b for b in p))
    print('Pareto abstract types',p)
    def words(n,d,A=()):
        if not n:yield A
        for s,c,m in p:
            if n>=s and d>=c:
                yield from words(n-s,d-c,A+((s,c,m),))
    for n,N in [(46,1240),(47,714)]:
        cnt=0
        for a in words(n,143-2*n):
            if a>min(a[i:]+a[:i] for i in range(len(a))):
                continue
            cnt+=1
            assert any(sum(x[0] for x in w)<=23 and sum(x[2] for x in w)>=64-n
                       for i in range(len(a)) for j in range(1,len(a))
                       for w in [(a+a)[i:i+j]])
        assert cnt==N
        print(n,'canonical Pareto words',cnt,'all have a 23-seat sector reaching',64-n)

if __name__=='__main__':
    lower_bound()
    cyclic()
