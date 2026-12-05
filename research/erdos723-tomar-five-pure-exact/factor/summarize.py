from json import load
from pathlib import Path
from re import fullmatch
import sys
run=Path(sys.argv[1] if len(sys.argv)>1 else '.')
exp=[15508,4700,2338,1215,1800,366,2432,152,14,29,10,1160,554,132,1,33]
J=load(open(run/'EXTERIOR.log'));assert J=={'count':exp,'viable':2460}
counts=[];matched=0
names=sys.argv[2:] or [f'{i:02}' for i in range(16)]
for k in names:
    s=(run/'logs'/f'{k}.ok').read_text().strip()
    q=fullmatch(r'RESULT (\d\d) start 0 stop (\d+) gates (\d+) cached (\d+) survivors (\d+) prefix((?: \d+){5})',s)
    assert q and q[1]==k and int(q[2])==exp[int(k)],s
    a=(run/'logs'/f'{k}.log').read_text().splitlines()
    assert len(a)==2+int(q[5]) and a[0].startswith(f'CHART {k} q zero=') and a[-1]==s
    assert a[0].split('=')[1].strip()==(run/'exterior'/f'{k}.txt').read_text().strip()
    for rec in a[1:-1]:
        f=fullmatch(r'PASS_MATCHED exterior (\d+) internal ((?:\d+ ){5})',rec)
        assert f
        loc=run/'survivors'/f'{k}-{f[1]}-{"".join(f[2].split())}.log'
        line=loc.read_text().splitlines()
        assert len(line)>=132 and line[0]==f'RAW {k} {f[1]}'
        g=fullmatch(r'ASSESS (\d+) (\d+) oriented tests 65 matched failures (\d+) unmatched failures (\d+) closed planes (\d+) maximum line multiplicity (\d+)',line[-1])
        assert g and g[1]==k and g[2]==f[1] and int(g[3])==0
        assert int(g[4])>0 or int(g[6])>2, line[-1]
        matched+=1
        print(line[-1])
    P=[int(i) for i in q[6].split()]
    assert P[0]==6*int(q[2]) and P[1]==36*int(q[2]) and P[-1]==int(q[5])
    counts.append((int(q[2]),int(q[3]),int(q[4])))
    print(s)
print("PASS",len(names),"charts;",sum(a for a,_,_ in counts),"exteriors;",
      sum(a for a,_,_ in counts)*6**5,"represented complete ambient presentations;",
      sum(g for _,g,_ in counts),"literal gates;",sum(c for _,_,c in counts),"exact cache hits;",matched,"matched survivors; zero remaining after necessary gates")
