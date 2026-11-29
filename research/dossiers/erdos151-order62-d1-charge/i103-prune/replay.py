from collections import Counter
from hashlib import sha256
from io import BytesIO
from itertools import product
from pathlib import Path
import json, subprocess, tarfile, tempfile
from sys import argv

def Atlas(links):
    caps={}
    for kind,E in enumerate(links):
        N=[{y if x==u else x for x,y in E if u in (x,y)} for u in range(8)]
        for root,H in enumerate(N):
            far=set(range(8))-H-{root}
            w={v:max(0,2-len(N[v]&H)) for v in far}
            if len(H)>=3:
                assert all(w[v]<=1 for v in far)
            eligible=[(x,y) for x,y in E if x in far and y in far and w[x] and w[y]]
            best=0
            for M in product(*[range(1+min(w[x],w[y])) for x,y in eligible]):
                load=Counter()
                for (x,y),m in zip(eligible,M):
                    load[x]+=m
                    load[y]+=m
                if all(load[x]<=w[x] for x in far):
                    best=max(best,sum(M))
            caps[kind,root,len(H)]=best
    assert Counter((d,x) for (_,_,d),x in caps.items())=={
           (2,1):2,(2,2):14,(2,3):6,(3,0):8,(3,1):16,(3,2):4,(4,0):6}
    assert [(i,r) for (i,r,d),n in caps.items() if d==3 and n==2]==[(3,4),(3,5),(3,6),(3,7)]
    return caps

def run(path,leaf):
    data=json.loads((path/'local-data.json').read_bytes())
    archive=b''.join((path/'multi-loss'/f'many-loss-replay.tar.gz.part{i}').read_bytes() for i in range(4))
    assert sha256(archive).hexdigest()=='e164adfb60381351e054dfc24f3f920760f179ef1a40328d66367a41b246d74a'
    with tarfile.open(fileobj=BytesIO(archive),mode='r:gz') as t:
        shapes=json.load(t.extractfile('replay/ghost22-pseudo-loss2-shapes.json'))
    Atlas(data['marked8'])
    ids=(41,47,52)
    charts=data['charts']
    assert len(charts)==12
    rows=[f'{len(charts)} {len(ids)}']
    for j,O in sorted(charts.items(),key=lambda a:int(a[0])):
        assert len(O)==9 and sum(x.bit_count() for x in O)==28
        assert all(not (a>>u&1) and all((a>>v&1)==(b>>u&1) for v,b in enumerate(O)) for u,a in enumerate(O))
        rows.append(' '.join(map(str,[j,*O])))
    for j in ids:
        z,s,loss,target,D=shapes[j]
        assert (z,s,loss,target,len(D))==(0,0,2,-1,22)
        assert all(min(e)<9 for e in D)
        q=Counter(x for e in D for x in e)
        assert sorted(q[i] for i in range(9))==[2,2,3,3,3,3,3,3,3]
        rows.append(' '.join(map(str,[j,len(D),*[x for e in D for x in e]])))
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'census'
        subprocess.run(['c++','-O2','-std=c++17',str(leaf/'census.cpp'),'-o',str(exe)],check=True)
        result=subprocess.run([exe],input='\n'.join(rows)+'\n',text=True,check=True,capture_output=True).stdout
    assert [l for l in result.splitlines() if ' ALL ' in l]==[
        f'{j} ALL 4805280 3520456 909336 19440 356048' for j in ids
    ]
    print('shape chart tested impossible forces-BASE debt-cut residual')
    print(result,end='')

if __name__=='__main__':
    leaf=Path(__file__).resolve().parent
    run(Path(argv[1]).resolve() if len(argv)>1 else leaf.parent,leaf)
