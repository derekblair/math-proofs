import ast
import sys

ROWS = [(6,1225), (36,1225), (98,225)]
EXPECTED = [(q,r,s) for q,r in ROWS for s in (-1,1)]

def rad(n):
    t,p=1,2
    while p*p<=n:
        if n%p==0:
            t*=p
            while n%p==0:
                n//=p
        p+=1
    return t*n

def verify(lines):
    rows={}
    valid=[]
    ended=False
    for line in lines:
        line=line.rstrip("\n")
        if line=="CERTIFIED-THUE-END":
            assert not ended, "duplicate end marker"
            ended=True
            continue
        tag,q,r,s,raw=line.split("\t")
        q,r,s=map(int,(q,r,s))
        assert not ended and tag=="THUE" and (q,r,s) in EXPECTED and (q,r,s) not in rows
        pts=ast.literal_eval(raw)
        assert type(pts)==list
        row=set()
        for item in pts:
            assert type(item)==list and len(item)==2
            X,Y=item
            assert type(X)==type(Y)==int
            assert (X,Y) not in row
            row.add((X,Y))
            assert X**3-q*r*r*Y**3==s*r*r
            if X<=0 or Y<=0 or X%r:
                continue
            a,b=Y,X//r
            U,V=q*a**3,r*b**3
            assert V-U==s
            if a%rad(q)==0 and b%rad(r)==0:
                valid.append((min(U,V),max(U,V),q,r,a,b))
        rows[q,r,s]=row
    assert ended and list(rows)==EXPECTED
    for q,r in ROWS:
        assert rows[q,r,-1]=={(-X,-Y) for X,Y in rows[q,r,1]}
    return rows,valid

if __name__=="__main__":
    rows,valid=verify(sys.stdin)
    print("Point counts", [(key,len(row)) for key,row in rows.items()])
    print("Positive 3-full pairs",valid)
