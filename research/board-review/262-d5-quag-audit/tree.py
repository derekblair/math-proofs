# Quagmire independent prefix-tree builder for D=5, target 1/3.
# Sound semantics (own): children = all 9-bit masks (root: nonzero); validity = exact SAT
# on horizon m+8 (degree<=5 + transitivity clauses); terminal = no pending forward edge
# (checked exactly: counterexample iff every internal row 3C-E<0); otherwise pruned by a
# Cleveland record (verified independently by quag_d5 C), or by an own exact 1/2-row cert,
# else expanded. Reports open nodes.
import json,subprocess,collections,sys,os
D=5;BW=9
BIN='/var/tmp/quag_d5'
p=subprocess.Popen([BIN],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
def q(line):
    p.stdin.write(line+'\n'); p.stdin.flush(); return p.stdout.readline().strip()
d=json.load(open('/workspace/research/board-review/d5cert/grouped-enhanced-d5-certificates.json'))
rec={tuple(r[0]):(r[1],r[2]) for r in d['records']}
drop=set()
if os.environ.get('QUAG_DROP_RECORD'): drop.add(tuple(json.loads(os.environ['QUAG_DROP_RECORD'])))
noown=bool(os.environ.get('QUAG_NO_OWN'))
# verified record table from the C check run
Cout=[l.split() for l in open(os.environ.get('QUAG_COUT','/var/tmp/quag_C.out'))]
verified={tuple(r[0]):(c[0]=='0' and int(c[3])==0 and int(c[1])>0) for r,c in zip(d['records'],Cout)}
def pending(pre):
    m=len(pre)
    return any((pre[i]>>(dd-1))&1 for i in range(m) for dd in range(1,BW+1) if i+dd>=m)
st=collections.Counter(); bydepth=collections.Counter(); used=set(); own=[]; opened=[]; terms=[]; maxdepth=0
recInvalid=[]
stack=[()]
while stack:
    node=stack.pop(); m=len(node)
    for wv in range(1 if m==0 else 0, 512):
        ch=node+(wv,); st['visited']+=1
        sline='%d %s'%(len(ch),' '.join(map(str,ch)))
        if q('S '+sline)!='1':
            st['invalid']+=1
            if ch in rec: recInvalid.append(ch)
            continue
        maxdepth=max(maxdepth,len(ch))
        if not pending(ch):
            st['terminal']+=1
            vals=list(map(int,q('T '+sline).split())); E=vals[0]; rows=vals[1:]
            if rows and all(v<0 for v in rows): terms.append(ch)
            continue
        if ch in rec and ch not in drop:
            if not verified[ch]: opened.append(('badrecord',ch)); continue
            used.add(ch); st['pruned_'+rec[ch][0]]+=1; bydepth[len(ch)]+=1; continue
        if not noown:
            r=q('Q '+sline)
            if r!='NONE': own.append((ch,r)); st['own_'+r.split()[0]+r.split()[1]]+=1; continue
        if len(ch)>=8: opened.append(('depthcap',ch)); continue
        st['expanded']+=1; stack.append(ch)
print(json.dumps(dict(stats=st,maxdepth=maxdepth,records_used=len(used),records_total=len(rec),
  records_unused=len(rec)-len(used),records_at_invalid=len(recInvalid),terminal_counterexamples=[list(t) for t in terms],
  open=[(a,list(b)) for a,b in opened][:50], n_open=len(opened), pruned_by_depth=dict(bydepth)),default=int))
json.dump(dict(own=[(list(a),b) for a,b in own],unused=[list(k) for k in rec if k not in used],recInvalid=[list(x) for x in recInvalid]),open('/var/tmp/quag_tree_detail%s.json'%os.environ.get('QUAG_TAG',''),'w'))
