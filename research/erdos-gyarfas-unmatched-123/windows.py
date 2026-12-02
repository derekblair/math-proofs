from collections import Counter
def dy(x):return x>=4 and x&(x-1)==0
def allowed(n):return [i for i in range(3,n) if all(not dy(i+j) for j in (3,5,6,8))]
def verify(X,Y):
    if any(not any(dy(x+t) for x in Z) for Z in (X,Y) for t in (0,1,2,4)):return False
    return all(any(dy(x+y+t) for x in X for y in Y) for t in (0,1,2,3,4,5,7))
def solve(n,m):
    A=allowed(n);B=allowed(m)
    cnt=0;IT=[]
    for b in range(1<<len(A)):
        X=[x for i,x in enumerate(A) if b>>i&1]
        Y=[y for y in B if all(not dy(x+y+s) for x in X for s in (6,8,9))]
        if not verify(X,Y):continue
        # force A inclusion maximal compatible with this B, to group exact worlds
        X=[x for x in A if all(not dy(x+y+s) for y in Y for s in (6,8,9))]
        IT.append((tuple(X),tuple(Y)))
    IT=set(IT); print(n,m,len(A),len(B),len(IT),flush=True)
    C=[]
    for X,Y in sorted(IT):
        if len(IT)<50:print(X,Y)
        C.append((X,Y))
    for t in range(2):
        if IT:
            forced=set.intersection(*(set(z[t]) for z in IT))
            witnessed=[]
            for f in tuple(forced):
                for X,Y in IT:
                    U,V=(X,Y) if t==0 else (Y,X)
                    if verify(set(U)-{f},V):break
                else:witnessed.append(f)
            print(t,'possibly universal compatible',sorted(forced),'genuinely forced',sorted(witnessed))
    return C
if __name__=='__main__': solve(25,29)
