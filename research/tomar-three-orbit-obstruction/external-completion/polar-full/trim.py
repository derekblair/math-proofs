from pathlib import Path
from sys import argv
fold=argv[1]
I=fold+'.cnf'; P=fold+'.lrat'
with open(I,'rb') as f:
    _,_,n,m=f.readline().split();m=int(m);n=int(n)
steps={}
with open(P,'rb') as f:
    while True:
        off=f.tell(); ln=f.readline()
        if not ln:break
        row=ln.split()
        if row[1]==b'd':continue
        i=int(row[0]);assert i>m
        steps[i]=off
        if row[1]==b'0':end=i;break
with open(P,'rb') as f:
    need=set();todo=[end]
    while todo:
        i=todo.pop()
        if i in need:continue
        need.add(i)
        if i>m:
            f.seek(steps[i]);row=f.readline().split()
            z=row.index(b'0',1)
            H=list(map(int,row[z+1:-1]));assert all(0<j<i for j in H)
            todo.extend(H)
    ren={j:i for i,j in enumerate(sorted(need),1)}
    nr=sum(i<=m for i in need)
    with open(I,'rb') as source,open(fold+'-trim.cnf','wb') as out:
        source.readline();out.write(f'p cnf {n} {nr}\n'.encode())
        for i,ln in enumerate(source,1):
            if i in need:out.write(ln)
    with open(fold+'-trim.lrat','w') as out:
        for i in sorted(need):
            if i<=m:continue
            f.seek(steps[i]);row=f.readline().decode().split();z=row.index('0',1)
            print(ren[i],*row[1:z],0,*[ren[int(j)] for j in row[z+1:-1]],0,file=out)
print(fold,len(need)-nr,nr)
