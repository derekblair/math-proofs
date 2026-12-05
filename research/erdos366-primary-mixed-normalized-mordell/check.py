import hashlib,re,subprocess
from urllib.parse import quote
from collections import Counter
from math import gcd,isqrt

B=10**7
PINS=["5ad1afe4b3f64fbebfc8939e297782392c0b04d544d51d2a50f97732b44ab903","835829d38083550f3072c4f3eb4dac469e1ac45a104b18b475798aa78c1522ee","d6e6b55efd94880266ecf029637f0a4a851b3b92f391e238fbee0f71d141869b","3bbe72532eb392245934337bd9f06b4ea1a0fc68a3deb8010a889a068f21346b","dff4d04f3522bb00490a112119e2f1e79ef70a346b218ee2200a8215e20bd642","8d1253476a7fa9c3ed1b6039d4e9d94203bc2af35fe33b56a9bd8d7ea0fb579e","f757392a2d51469e2cf99244ff2c6c3ba4ee1af4d94aea551dbe151b2993e0da","ac6040e4144d5b51dca8b7c9cac48f87976dbda5978211f425e38d7054ffc257","6f2b3c427adec1fe814406fa30360856eebb4db4ecc410cb21fc10ec613fc778","c46be49768fb5cf49897695dc923e11665e24130a2fa806ef1266d7b20b11f1a"]
base="https://personal.math.ubc.ca/~bennett/"
H=re.compile(rb"^(-\d+)\s+(\d+)\s+")
P=re.compile(rb"\[\s*(-?\d+)\s*,\s*(-?\d+)\s*\]")
TABLE={1:167,2:729968,3:23,4:67639,5:10,6:23531,7:3,8:7318,9:6,10:2912,11:4,12:1351,14:655,16:340,18:238,20:160,22:107,24:71,26:37,28:20,30:15,32:8,34:8,36:2,38:1,40:1,42:1,44:2,46:2,48:1,50:2,66:1}
assert sum(TABLE.values())==B-9165396

def fact(n):
    d,f=2,{}
    while d*d<=n:
        while n%d==0:
            f[d]=f.get(d,0)+1
            n//=d
        d+=1
    if n>1:
        f[n]=1
    return f

def roster():
    K={}
    for d in range(1,216):
        if any(e>1 for e in fact(d).values()):
            continue
        for q in range(1,isqrt(B//(d**3))+1):
            if gcd(d,q)!=1:
                continue
            f=fact(q)
            if any(e>2 for e in f.values()):
                continue
            k=d**3*q*q
            assert k not in K
            rad=1
            for p in f:
                rad*=p
            K[k]=(d,q,rad)
    return K

def files():
    yield "0-10^6.pdf"
    for x in range(1,10):
        a="10^6" if x==1 else f"{x}*10^6"
        y=x+1
        b="10^7" if y==10 else f"{y}*10^6"
        yield f"{a}-{b}.pdf"

K=roster()
D=[d for d in range(1,216) if all(e==1 for e in fact(d).values())]
inv={}
for q in range(1,isqrt(B)+1):
    f=fact(q)
    if any(e>2 for e in f.values()):
        continue
    rad=q
    for p,v in f.items():
        if v==2: rad//=p
    for d in D:
        k=q*q*d**3
        if k>B: break
        if gcd(q,d)==1:
            assert k not in inv
            inv[k]=(d,q,rad)
assert K==inv and (len(K),max(K))==(4563,9998244)
assert sum(k*r**6 > (563559976 if q==1 else 149875899392) for k,(d,q,r) in K.items())==4128
assert sum(k*r**6>197356395591 for k,(d,q,r) in K.items())==4117
print('target shifts',len(K),'maximum',max(K),flush=True)
seen=set()
cands=set()
solutions=set()
stats=Counter()
tot=Counter()
for ix,fn in enumerate(files()):
    pdf=subprocess.check_output(['curl','-fsSL','--retry','3','--max-time','120',base+quote(fn)])
    assert hashlib.sha256(pdf).hexdigest()==PINS[ix], ("upstream file changed",fn)
    tx=subprocess.check_output(['pdftotext','-layout','-','-'],input=pdf)
    active=-ix*10**6
    counts=Counter()
    want=got=0
    for raw in tx.splitlines():
        line=raw.strip()
        if not line: continue
        m=H.match(line)
        if m:
            assert want==got,(ix,active,want,got)
            k,n=int(m[1]),int(m[2])
            assert ix*10**6 < -k <= (ix+1)*10**6 and k<active,(ix,k,active)
            active,want,got=k,n,0
            line=line[m.end():]
            counts[n]+=1
            if -active in K:
                assert -active not in seen
                seen.add(-active)
        assert active<0 and not P.sub(b'',line).strip(),(ix,active,line)
        for m in P.finditer(line):
            X,Y=int(m[1]),int(m[2])
            assert Y*Y==X**3+active
            got+=1
            if -active not in K: continue
            stats["points"]+=1
            if X<=0 or Y<=0: continue
            stats["positive"]+=1
            d,q,rad=K[-active]
            if X%(d*q) or Y%(d*d*q): continue
            a,b=Y//(d*d*q),X//(d*q)
            U,V=d*a*a,q*b*b*b
            assert V-U==1
            row=(U,V,d,q,a,b)
            assert row not in cands
            cands.add(row)
            if a%d==0: stats["lower2"]+=1
            if b%rad==0: stats["upper3"]+=1
            if a%d==0 and b%rad==0: solutions.add(row)
    assert want==got
    print(ix,fn,len(pdf),hashlib.sha256(pdf).hexdigest(),sum(counts.values()),sum(n*c for n,c in counts.items()),flush=True)
    tot+=counts
assert tot==TABLE, (tot-Counter(TABLE),Counter(TABLE)-tot)
print('all rows',sum(tot.values()),'all point tokens',sum(n*c for n,c in tot.items()),flush=True)
print('seen targets',len(seen),'no integral point targets',len(K)-len(seen),dict(stats),flush=True)
print('relaxed candidates',len(cands),'largest',max(cands),flush=True)
print('mixed solutions',sorted(solutions))

assert (len(seen),len(cands),len(solutions))==(1126,211,0)
assert tuple(stats[a] for a in ["points","positive","lower2","upper3"])==(3295,1581,103,21)
def dig(rows):
    return hashlib.sha256("".join(",".join(map(str,row))+"\n" for row in sorted(rows)).encode()).hexdigest()
print("canonical roster SHA",dig((k,*v) for k,v in K.items()))
print("inverse-valid candidate SHA",dig(cands))
lower=[row for row in cands if row[4]%row[2]==0]
upper=[row for row in cands if row[5]%K[row[2]**3*row[3]**2][2]==0]
print("largest valid lower-2-full near miss",max(lower),"upper obstruction",fact(max(lower)[1]))
print("largest valid upper-3-full near miss",max(upper),"lower obstruction",fact(max(upper)[0]))
