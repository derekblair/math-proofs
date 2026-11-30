from math import comb

def nfa(t):
    # phase j means j leading ones of the token are already read.
    U = tuple(('u',j) for j in range(t-1))
    W = tuple(('w',k,j) for k in range(t) for j in range(min(k+1,t-1)))
    F = ('sink',)
    S = U + W + (F,)
    def out(s,a):
        if s==F:return (F,)
        j=s[-1]
        h=None if a==0 or j==t-2 else j+1
        if h is not None:
            y=s[:-1]+(h,)
            return (y,) if y in S else ()
        token=j+a
        if s[0]=='u':return (('u',0),('w',token,0))
        if token>s[1]:return ()
        if token==s[1]:return (('w',s[1],0),F)
        return (('w',s[1],0),)
    E={(s,a):set(out(s,a)) for s in S for a in (0,1)}
    assert len(S)==(t*t+3*t-2)//2
    return S,('u',0),F,E

def formula(t,w):
    j=0;tokens=[]
    for a in w:
        if a==0 or j==t-2:
            tokens.append(j+a);j=0
        else:j+=1
    def tier(k,ts):
        H=[[]]
        for a in ts:
            if a==k:H.append([])
            else:H[-1].append(a)
        return comb(len(H)-1,2)+(sum(tier(k-1,h) for h in H) if k else 0)
    return tier(t-1,tokens)

def test(t,N):
    S,initial,done,E=nfa(t)
    def step(D,b):
        d={}
        for x,c in D.items():
            for y in E[x,b]:
                d[y]=d.get(y,0)+c
        return d
    def gen(n,w,D):
        if n==0:
            yield w,D.get(done,0)
            return
        for b in (0,1):yield from gen(n-1,w+(b,),step(D,b))
    for n in range(N+1):
        z=0;m=None
        for w,c in gen(n,(),{initial:1}):
            assert c==formula(t,w),(t,n,w,c,formula(t,w))
            if c==0:z+=1
            else:m=c if m is None else min(c,m)
        print(t,len(S),n,z,m,flush=True)
if __name__=='__main__':
    for t,L in [(2,13),(3,17),(4,13),(5,12)]:
        test(t,L)
