import itertools, sys
def closure(S,n,m):
    C=set(S); 
    rules=[((-1,-1),(1,1)),((1,-1),(-1,1)),((-1,0),(1,0)),((0,-1),(0,1)),((0,-1),(-1,0)),((0,-1),(1,0)),((1,0),(0,1)),((-1,0),(0,1))]
    ch=True
    while ch:
        ch=False
        for i in range(n):
            for j in range(m):
                if (i,j) in C: continue
                for (a,b),(c,d) in rules:
                    if (i+a,j+b) in C and (i+c,j+d) in C: C.add((i,j)); ch=True; break
    return len(C)==n*m
def count(n,m):
    cells=[(i,j) for i in range(n) for j in range(m)]
    for s in range(1,n*m+1):
        c=sum(1 for S in itertools.combinations(cells,s) if closure(S,n,m))
        if c: return s,c
if __name__=="__main__":
  for m in range(2,14):
     g,a=count(2,m); k=(m-1)//2
     print(m,g,a, (k+1)*(3*k+2)*2**(k-1) if m%2 else k*2**k, flush=True)
