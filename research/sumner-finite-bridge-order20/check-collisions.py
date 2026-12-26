from collections import Counter

def add(A,x,y):
    A[x].append((y,1))
    A[y].append((x,-1))

def encode(A,v,p=-1,s=1):
    return '('+''.join(sorted(('+' if s*e>0 else '-')+encode(A,w,v,s)
                             for w,e in A[v] if w!=p))+')'

def degree(A):
    return max(sum(e==-sign for _,e in adj) for adj in A for w,sign in adj if len(A[w])==1)

def canonical(A):
    return min(encode(A,v,s=s) for v in range(len(A)) for s in [-1,1])

for d in range(2,17):
    n=2*d+2
    star=[[] for _ in range(n)]
    for w in range(1,n):
        add(star,0,w) if w>d else add(star,w,0)
    assert degree(star)==d+1
    tied={}
    for branch_sign in (-1,1):
        for inner_sign in (-1,1):
            A=[[] for _ in range(n)]
            for w in range(1,n-1):
                add(A,0,w) if w>d else add(A,w,0)
            stem=1 if branch_sign==-1 else d+1
            add(A,stem,n-1) if inner_sign==1 else add(A,n-1,stem)
            assert degree(A)==d
            tied[encode(A,0)]=canonical(A)
    assert len(tied)==4 and sorted(Counter(tied.values()).values())==[2,2]
    D=[[] for _ in range(n)]
    add(D,0,1)
    for w in range(2,d+2):
        add(D,w,0) if w==2 else add(D,0,w)
    for w in range(d+2,n):
        add(D,1,w) if w==d+2 else add(D,w,1)
    assert degree(D)==d
    assert encode(D,0,s=-1)==encode(D,1)
    assert canonical(D) not in tied.values()
print('Every d=2..16: one rejected mixed star, four unique tied-sign raw words in two reversal pairs, one shared double-center word.')
def reversed_windmill(q):
    r=len(q); A=[[] for _ in range(sum(q)+r+2)]
    v=r+1
    for u,s in enumerate(q):
        add(A,r,u)
        for _ in range(s):
            add(A,v,u)
            v+=1
    add(A,0,v)
    assert v+1==len(A)
    return A
W=reversed_windmill((8,2,2,2))
assert len(W)==20 and degree(W)==9
assert encode(W,0)=='(+()-()-()-()-()-()-()-()-()-(+(-()-())+(-()-())+(-()-())))'
print('Width-eight order-20 residue is exactly the reversed (8,2,2,2) private-inleaf windmill.')
