# Negative controls for the independent D5 audit.
import subprocess,json,os,random
BIN='/var/tmp/quag_d5'
def run(inp,env=None):
    e=dict(os.environ); e.update(env or {})
    return subprocess.run(['prlimit','--as=8000000000',BIN],input=inp,capture_output=True,text=True,env=e).stdout.strip().split('\n')
L=[l.split() for l in open('/var/tmp/quag_C.txt')]
# NC1: perturb weights of every record (drop last pair if >=2 pairs; else move the single row to idx+1)
pert=[]
for l in L:
    m=int(l[1]); k=l[2+m]; nW=int(l[3+m]); pairs=l[4+m:]
    if nW>=2: newp=pairs[:-2]; nW2=nW-1
    else: newp=[str(int(pairs[0])+1),pairs[1]]; nW2=1
    pert.append(' '.join(l[:3+m]+[str(nW2)]+newp))
out=run('\n'.join(pert)+'\n')
fails=sum(1 for o in out if o.split()[0]!='0' or int(o.split()[3])>0)
print('NC1 perturbed records',len(pert),'rejected',fails)
# NC1b: one tightened weight: for multi-row records, decrement the largest weight by 1 -> count rejected
pert2=[]
for l in L:
    m=int(l[1]); nW=int(l[3+m]); pairs=l[4+m:]
    if nW<2: continue
    vals=[int(pairs[2*i+1]) for i in range(nW)]; j=max(range(nW),key=lambda i:vals[i])
    if vals[j]<=1: continue
    pp=list(pairs); pp[2*j+1]=str(vals[j]-1); pert2.append(' '.join(l[:4+m]+pp))
out2=run('\n'.join(pert2)+'\n')
print('NC1b largest-weight-minus-1 records',len(pert2),'rejected',sum(1 for o in out2 if int(o.split()[3])>0))
# NC2: drop one type. Build lambda' (a record's weights moved by one unit on one row) that is
# nonnegative on every column except exactly one type c. Then lambda' passes on the roster with
# type c dropped, and the full roster rejects it.
found=None
for l in L[:3000]:
    m=int(l[1]); k=l[2+m]
    if k!='O': continue
    pre=' '.join(l[1:2+m]); nW=int(l[3+m]); pr=l[4+m:]
    lam={int(pr[2*i]):int(pr[2*i+1]) for i in range(nW)}
    P=run('P %s O\n'%pre); nr,nc=map(int,P[0].split()); cols=[list(map(int,x.split())) for x in P[1:1+nc]]
    for x in range(nr):
        for delta in (1,-1):
            l2=dict(lam); l2[x]=l2.get(x,0)+delta
            if l2[x]<0: continue
            if l2[x]==0: del l2[x]
            if not l2: continue
            neg=[c for c in range(nc) if sum(a*cols[c][r] for r,a in l2.items())<0]
            if len(neg)==1: found=(pre,l2,neg[0]); break
        if found: break
    if found: break
pre,l2,c=found
cert=' '.join('%d %d'%(r,a) for r,a in sorted(l2.items()))
line='C %s O %d %s\n'%(pre,len(l2),cert)
full=run(line)[0].split(); red=run(line,{'QUAG_DROP_TYPE':str(c)})[0].split()
x=cert
print('NC2 node',pre,'perturbed weights',cert,'dropped type',c,'full-roster negative columns',full[3],'reduced-roster negative columns',red[3])
print('NC2b roster columns checked full',full[1],'with type dropped',red[1])
json.dump(dict(NC1=[len(pert),fails],NC1b=[len(pert2)],NC2=dict(node=pre,cert=x,type=c,full_neg=full[3],reduced_neg=red[3])),open('/var/tmp/quag_controls.json','w'))
