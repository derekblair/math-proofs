import hashlib, re, subprocess
from math import isqrt
from urllib.parse import quote

B=10**7
base="https://personal.math.ubc.ca/~bennett/"
header=re.compile(rb"^(\d+)\s+(\d+)\s+")
point=re.compile(rb"\[\s*(-?\d+)\s*,\s*(-?\d+)\s*\]")
maxodd = isqrt(B//16)
maxeven = 2*isqrt(B)

def factor(n):
    f={}
    p=2
    while p*p<=n:
        while n%p==0:
            f[p]=f.get(p,0)+1
            n//=p
        p+=1
    if n>1:
        f[n]=1
    return f

def iroot3(n):
    L,H=0,1<<(1+(n.bit_length()+2)//3)
    while H-L>1:
        m=(L+H)//2
        if m**3<=n:
            L=m
        else:
            H=m
    return L

def assignments(f):
    pairs=[(1,1,1,1)]
    for p,v in f.items():
        pairs=[new for a,b,c,d in pairs for new in ((a*p**v,b,c*p,d),(a,b*p**v,c,d*p))]
    return pairs

def build_roster():
    Rmap={}
    for R in range(1,maxeven+1):
        if R%2 and R>maxodd:
            continue
        f=factor(R)
        if max(f.values(),default=0)>2:
            continue
        k=16*R*R if R%2 else (R//2)**2
        # Same k can occur for odd R and even 8R, but the latter is not cube-free.
        assert k not in Rmap
        Rmap[k]=(R,assignments(f))
    return Rmap

def files():
    yield "0-10^6n.pdf"
    for x in range(1,10):
        a="10^6" if x==1 else f"{x}*10^6"
        y=x+1
        b="10^7" if y==10 else f"{y}*10^6"
        yield f"{a}-{b}n.pdf"

M=build_roster()
print('Roster',maxodd,maxeven,len(M),sum(len(v[1]) for v in M.values()),flush=True)
raw=positive=tested=0
seen=set()
candidate=set()
survivor=set()
totalrows=totalpts=0
for ix,fn in enumerate(files()):
    pdf=subprocess.check_output(['curl','--fail','--silent','--show-error','--location','--retry','2','--max-time','120',base+quote(fn)])
    assert hashlib.sha256(pdf).hexdigest()==["5ee7772c7a1f7dfbc468fd6a5333f49bce69817f994d784324197b9fab68b235","942d1abd37f1f6de26403adc0a25c6304c8ef0160a61b51c5ca91cf5a64dfe7c","ac09be9b01cbc71e0505004b4f9feedf8bea100d71bb51441388109ea8e405fb","f59e55c81e8eaa6c87537728c7681cf01baafb4c5d02ccae8475dd8c0fb4305e","89ab3b15365437383c4ee621b560954fe6b4d597e4b412d1cc1dc7f2f8cf8f7c","0c83dd90ef392bf2bf5eb2000bab1a5558ca4d129a655a68fbabd1ed5e6fc6aa","32f16b42451e523105928676c2e4cb9991dec5b99683c9919bcda7fc7db87fd1","f417e6db67dd8b47250a1c151f5024a82ece1a84a04424704de975e971c47889","9b539ff991a6b943c88cc727e84c90fb9fafca855515465bf1c8d007d0300baf","48c3e087988a8d0231de301743f6aa05e53567abe1ddd7eac4e50049d540a202"][ix], ('upstream PDF changed',fn)
    tx=subprocess.check_output(['pdftotext','-layout','-','-'],input=pdf)
    nrows=np=0
    active=-1
    expect=got=0
    for physical in tx.splitlines():
        line=physical.strip()
        if not line: continue
        match=header.match(line)
        if match:
            assert got==expect,(fn,active,expect,got,line)
            k,n=int(match[1]),int(match[2])
            assert ix*10**6<k<=(ix+1)*10**6 and k>active,(fn,k,active)
            active,expect,got=k,n,0
            line=line[match.end():]
            nrows+=1
            if k in M:
                assert k not in seen
                seen.add(k)
        assert active>0 and not point.sub(b'',line).strip(),(fn,active,line)
        for m in point.finditer(line):
            x,y=int(m[1]),int(m[2])
            assert y*y==x*x*x+active,(fn,active,x,y)
            got+=1
            np+=1
            if active not in M: continue
            raw+=1
            if x<=0 or y<=0: continue
            positive+=1
            R,pr=M[active]
            yn,yd=(y,4*R) if R%2 else (2*y,R)
            if yn%yd: continue
            s=yn//yd
            if s<3 or s%2==0: continue
            U,V=(s-1)//2,(s+1)//2
            for q,r,qr,rr in pr:
                if U%q or V%r: continue
                a,b=iroot3(U//q),iroot3(V//r)
                if q*a**3!=U or r*b**3!=V: continue
                assert x == (4 if R%2 else 1)*R*a*b
                candidate.add((U,V,q,r,a,b))
                if a%qr==b%rr==0:
                    survivor.add((U,V,q,r,a,b))
    assert expect==got,(fn,active,expect,got)
    print(ix,fn,len(pdf),hashlib.sha256(pdf).hexdigest(),nrows,np,flush=True)
    totalrows+=nrows
    totalpts+=np
assert seen==set(M),sorted(set(M)-seen)
print('Totals',totalrows,totalpts,'relevant points',raw,positive,'normalized neighbor pairs',len(candidate),'3-full pairs',len(survivor),flush=True)
print('largest unrestricted candidate:',max(candidate),flush=True)
print('All 3-full candidates:',sorted(survivor))
assert (totalrows,totalpts,raw,positive,len(candidate),len(survivor))==(1336138,3433314,9845,1727,207,0)
