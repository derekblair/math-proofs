# Column-value comparison (diagnostic only, run AFTER my code was frozen): my columns vs the
# columns produced by Cleveland's own functions, at every one of the 9,627 record nodes.
import subprocess,math,collections,sys
L=[l.split() for l in open('/var/tmp/quag_C.txt')]
def norm(v):
    g=0
    for x in v: g=math.gcd(g,x)
    return tuple(x//g for x in v) if g else tuple(v)
bad=0; ncols=0; B=400
for s in range(0,len(L),B):
    ch=L[s:s+B]; inp=''.join('P %s %s %s\n'%(l[1],' '.join(l[2:2+int(l[1])]),l[2+int(l[1])]) for l in ch)
    mine=subprocess.run(['prlimit','--as=8000000000','/var/tmp/quag_d5'],input=inp,capture_output=True,text=True).stdout.split('\n')
    his=subprocess.run(['node','/var/tmp/quag_hiscols.cjs'],input=inp,capture_output=True,text=True).stdout.split('\n')
    pm=ph=0
    for l in ch:
        nr,nc=map(int,mine[pm].split()); pm+=1
        A=[norm(list(map(int,mine[pm+i].split()))) for i in range(nc)]; pm+=nc
        hc=int(his[ph]); ph+=1
        H=[norm(list(map(int,his[ph+i].split()))) for i in range(hc)]; ph+=hc
        if l[2+int(l[1])]=='G': ok=set(A)==set(H)
        else: ok=collections.Counter(A)==collections.Counter(H)
        ncols+=nc; bad+=(not ok)
print('record nodes',len(L),'my columns',ncols,'nodes with column-set mismatch',bad)
