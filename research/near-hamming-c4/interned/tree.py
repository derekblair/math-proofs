from collections import Counter
class Intern:
    def __init__(self,n,stats):
        self.h=max(0,(max(1,n)-1).bit_length());self.nodes=[None,None]
        self.tab={};self.stats=stats
        self.zero=[0]
        for h in range(1,self.h+1):
            self.zero.append(self.put(h,self.zero[-1],self.zero[-1]))
    def put(self,h,l,r):
        self.stats['intern lookups']+=1
        key=(h,l,r)
        i=self.tab.get(key)
        if i is None:
            i=len(self.nodes);self.nodes.append((l,r));self.tab[key]=i
        return i
    def add(self,old,h,k):
        if not h:return 1
        L,R=self.nodes[old]
        mid=1<<(h-1)
        if k<mid:L=self.add(L,h-1,k)
        else:R=self.add(R,h-1,k-mid)
        return self.put(h,L,R)
    def root(self,X):
        old=self.zero[-1]
        for x in sorted(X):old=self.add(old,self.h,x)
        return old
    def diff(self,a,b,limit):
        out={};visits=0
        def go(x,y,h,i):
            nonlocal visits
            visits+=1
            if x==y:return
            if not h:
                assert x in (0,1) and y in (0,1)
                out[i]=x-y
                return
            A,B=self.nodes[x];C,D=self.nodes[y]
            go(A,C,h-1,i)
            if len(out)<limit:go(B,D,h-1,i+(1<<(h-1)))
        go(a,b,self.h,0)
        assert visits<=1+2*self.h*len(out)
        self.stats['difference visits']+=visits
        self.stats['difference calls']+=1
        self.stats['reported differences incl cutoffs']+=len(out)
        return out
