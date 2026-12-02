from collections import defaultdict,deque
from fractions import Fraction as Q

# Items 1..36 of §5.4, using the Fig. 2/3 bottom chain only.
C=[
((3,),Q(3,2)),((5,),Q(1)),((3,5),Q(8,3)),((3,5,3),Q(8,3)),((3,5),Q(8,3)),
((3,6),Q(2)),((3,6,5),Q(8,3)),((6,3,6),Q(10,3)),((6,3,6,5),Q(4)),
((3,5,6,3),Q(4)),((6,3,6,6,3),Q(5)),((3,6,6,3,6,6,3),Q(20,3)),
((3,6,6,3),Q(11,3)),((6,3,6,5,3),Q(16,3)),
((6,6),Q(2)),((6,6),Q(5,3)),((6,6,5),Q(8,3)),((6,6,5,3),Q(4)),
((6,6,6,3),Q(11,3)),((6,6),Q(7,6)),((6,5,6),Q(2)),
((9,3,5,3),Q(11,3)),((3,9,3,5,3),Q(29,6)),((3,9,3,5),Q(25,6)),
((5,3,9,3,5),Q(16,3)),((9,3,5),Q(19,6)),((3,9,3,5),Q(13,3)),
((5,9,3,5),Q(23,6)),((5,3,9,3,5),Q(11,2)),((5,3,9,3,5),Q(17,3)),
((9,5,3),Q(3)),((3,9,5,3),Q(25,6)),((9,3,6),Q(8,3)),
((3,9,3,6),Q(23,6)),((3,6,5,6,3),Q(13,3)),((5,3,9,5,9,3,5),Q(20,3))]
ignore={2,6,7,15,16,17,20,21}
refine={8:(3,6),28:(9,3,5)}
def profiles(chain,max_depth=2):
    s=len(chain)
    g=defaultdict(set)
    def edge(a,b):
        assert a!=b
        g[a].add(b);g[b].add(a)
    depth={i:0 for i in range(s+1)}
    t= s+1
    for i in range(s+1):
        edge(i,t)
        if i==s:break
        edge(i,i+1)
        for _ in range(chain[i]-3):
            u=max(g)+1
            edge(t,u);t=u
    stack=deque(depth)
    while stack:
        v=stack.popleft()
        for u in g[v]:
            if u not in depth:
                depth[u]=depth[v]+1
                stack.append(u)
    def dfs(path):
        v=path[-1]
        if v==s:
            yield len(path)-1-s
        else:
            for w in g[v]-set(path):
                if depth[w]<=max_depth:
                    yield from dfs(path+[w])
    return sorted(set(dfs([0])))


def verify():
    for i,(word,r) in enumerate(C,1):
        c=refine.get(i,word)
        extensions=profiles(c) if i not in ignore else [0]
        s=len(word)+1
        deficit=36*(Q(17,18)*s-r)
        m=extensions[-1]
        assert s<=8 and m<=10 and deficit>=0 and deficit.denominator==1
        assert 10*(s-m)<=deficit
        if m:
            assert {0,1,m-1,m}<=set(extensions)
            assert all(b-a<=2 for a,b in zip(extensions,extensions[1:]))
        print('type',i,s,int(deficit),','.join(str(x) for x in extensions))
    assert 10*1<=22 # uncovered seat
    for k in range(36,64):
        K=64-k
        deficit=143-2*k
        lower=(10*k-deficit+9)//10
        if k<=47:
            assert 4+k//2<28 and lower>=K and lower>10
        elif k>=49:
            chunks=(k-1)//17+1
            assert chunks<=4 and (lower+chunks-1)//chunks>=K
            assert (lower+chunks-1)//chunks>10
    print('64 route budgets: depths and chunk arithmetic checked through k=63')

def window48():
    bounds={1:22,2:14,3:6,4:16,5:14,6:0,7:14,8:16}
    def words(k,d,a=()):
        if not k:
            yield a
        for b,w in bounds.items():
            if k>=b and d>=w:
                yield from words(k-b,d-w,a+(b,))
    counts=0
    for a in words(48,47):
        if a>min(a[i:]+a[:i] for i in range(len(a))):
            continue
        counts+=1
        assert any(21<=sum(a[(i+t)%len(a)] for t in range(j))<=24
                   for i in range(len(a)) for j in range(1,len(a)))
    print('48-seat canonical support words',counts,'all have a 21–24 seat sector')

if __name__=='__main__':
    verify()
    window48()
