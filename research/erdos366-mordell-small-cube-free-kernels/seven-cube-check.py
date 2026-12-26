import hashlib,re,subprocess
from urllib.parse import quote
base="https://personal.math.ubc.ca/~bennett/"
H=re.compile(rb"^(-\d+)\s+(\d+)\s+")
P=re.compile(rb"\[\s*(-?\d+)\s*,\s*(-?\d+)\s*\]")
rs={-3*(4*3**i*7**j)**2: (i,j,4*3**i*7**j) for i in range(2) for j in range(3)}
seen=set()
tset=set()
for ix,fn in enumerate(["0-10^6.pdf","10^6-2*10^6.pdf"]):
    pdf=subprocess.check_output(['curl','-fsSL','--retry','2','--max-time','120',base+quote(fn)])
    assert hashlib.sha256(pdf).hexdigest()==["5ad1afe4b3f64fbebfc8939e297782392c0b04d544d51d2a50f97732b44ab903","835829d38083550f3072c4f3eb4dac469e1ac45a104b18b475798aa78c1522ee"][ix], ('upstream PDF changed',fn)
    tx=subprocess.check_output(['pdftotext','-layout','-','-'],input=pdf)
    active=-ix*10**6; nrows=np=want=got=0
    for phys in tx.splitlines():
        line=phys.strip()
        if not line: continue
        m=H.match(line)
        if m:
            assert want==got,(fn,active,want,got)
            k,n=int(m[1]),int(m[2])
            assert ix*10**6 < -k <= (ix+1)*10**6 and k<active,(fn,k,active)
            active,want,got=k,n,0
            line=line[m.end():]
            nrows+=1
            if k in rs: seen.add(k)
        assert active<0 and not P.sub(b'',line).strip(),(fn,active,line)
        for m in P.finditer(line):
            X,Y=int(m[1]),int(m[2])
            assert Y*Y==X**3+active
            got+=1; np+=1
            if active not in rs: continue
            i,j,K=rs[active]
            if X<1 or X%K or Y%K or (Y//K)%2==0: continue
            t=(Y//K-1)//2
            if abs(t)<2: continue
            z=X//K
            assert t*t+t+1==3**i * 7**j * z**3
            tset.add((t,i,j,z))
    assert want==got
    print(fn,len(pdf),hashlib.sha256(pdf).hexdigest(),nrows,np,flush=True)
assert seen==set(rs), sorted(set(rs)-seen)
assert {t[0] for t in tset}=={-19,-5,-3,-2,2,4,18}
print(sorted(tset))
for t,i,j,z in sorted(tset):
    N=abs(t**3-1)
    p=2
    w=N
    bad=[]
    while w>1:
        if p*p>w: p=w
        v=0
        while w%p==0:
            v+=1;w//=p
        if 0<v<3: bad.append((p,v))
        p+=1
    print(t,N,bad)
    assert bad
