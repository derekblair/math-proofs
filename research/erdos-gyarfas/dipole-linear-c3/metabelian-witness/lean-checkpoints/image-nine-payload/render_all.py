#!/usr/bin/env python3
"""Bind all original exact integer witnesses to the actual raw #155 slots."""
from pathlib import Path
from collections import defaultdict, Counter
import json,sys

HERE=Path(__file__).parent
DAG=HERE/'data'
sys.path.insert(0,str(DAG))
from render import RAW,params,traces

def lean_list(v):
    if isinstance(v,(list,tuple)):return '['+', '.join(map(lean_list,v))+']'
    return str(v)

def witness(w):
    ts,r,d,cs=w
    terms='['+', '.join(f'({c}, {lean_list(z)})' for c,z in zip(cs,ts,strict=True))+']'
    return f'⟨{d}, {lean_list(r)}, {terms}⟩'

def records(path):
    g=defaultdict(lambda:defaultdict(list));count=Counter()
    for l in path.read_text().splitlines():
        kind,cl,orb,n,role,*data=json.loads(l)
        g[f'{kind}-{cl}-{orb}'][n,role].append(data)
        count[role]+=1
    assert dict(count)=={
        'return':647,'child-basis':47474,'terminal-image':10097,
        'terminal-properness':632,'terminal-nonzero-image':203}
    return g,count

def extract(name,groups):
    kind,k,b=name.split('-')
    raw=RAW[name]; data=params(kind)[int(k)]; i,j=data[-1][int(b)]
    basis={0:groups[0,'return'][0][0]}
    tapes={ix:n for ix,n in enumerate(raw) if n is not None}
    trans={}
    for p,n in tapes.items():
        H,ret,_,_=groups[p,'return'][0]
        if p in basis:assert basis[p]==H
        basis[p]=H
        origin,start,word,kids=n
        _,ks=traces(data,i,j,origin,start,word)
        bykey=defaultdict(list)
        for ts,r,d,cs in groups[p,'child-basis']:
            assert ts[:-1]==H
            bykey[tuple(ts[-1])].append((ts,r,d,cs))
        assert set(bykey)==set(ks)
        trans[p]=[]
        for row,c in zip(ks,kids,strict=True):
            ws=bykey[row]
            target=[w[1] for w in ws]
            if c in basis:assert basis[c]==target
            basis[c]=target
            trans[p].append(ws)
    assert len(basis)==len(raw)
    count=Counter(nodes=len(raw),forks=len(tapes),slots=sum(map(len,trans.values())))
    out=[]
    for nd,n in enumerate(raw):
        H=basis[nd]
        if n is None:
            modes=['terminal-image','terminal-nonzero-image','terminal-properness']
            found=[(c,w) for c in modes for w in groups.get((nd,c),[])]
            assert len(found)==1
            role,vals=found[0]; count[role]+=1
            if role=='terminal-image':
                row,ans=vals; assert row in H
                leaf=f'.image {lean_list(row)} {lean_list(ans)}'
            else:
                ts,_,_,_=vals; assert ts==H
                k='pureImage' if role=='terminal-nonzero-image' else 'properness'
                leaf=f'.{k} {witness(vals)}'
            out.append(f'  ⟨{lean_list(H)}, none, [], some ({leaf})⟩,')
        else:
            rt,=groups[nd,'return']
            child='['+',\n    '.join('['+', '.join(map(witness,ws))+']' for ws in trans[nd])+']'
            count['child-basis']+=sum(map(len,trans[nd]))
            out.append(f'  ⟨{lean_list(H)}, some {witness(rt)}, {child}, none⟩,')
    return data,i,j,out,count,basis

def main(src,out,mode):
    groups,expect=records(src)
    assert set(groups)==set(RAW)
    out.mkdir(exist_ok=True)
    total=Counter()
    header=['import Payload']; recordsOut=[]
    for k,name in enumerate(sorted(RAW)):
        m,n,_,_,A,Ai,pairs=params(name.split('-')[0])[int(name.split('-')[1])]
        d,i,j,l,c,bases=extract(name,groups[name]); total+=c
        lbl=f'{k:03d}'
        spec=f'⟨{m}, {lean_list(A)}, {lean_list(i)}, {lean_list(j)}⟩'
        content=['import Payload',f'import Chart{lbl}','namespace NineAdapter',
                 'open NineDag IntegerWitnessChecker',
                 'set_option maxRecDepth 20000','set_option maxHeartbeats 0',
                 f'-- Actual raw atlas key: {name}',
                 f'def spec{lbl} : ImageSpec := {spec}',
                 f'def payload{lbl} : Payload := #[',*l,']',
                 f'theorem payloadOK{lbl} : checkPayload spec{lbl} data{lbl} payload{lbl} = true :=',
                 '  by decide',f'#print axioms payloadOK{lbl}','end NineAdapter']
        if mode in ('light','strict'):
            content[0]='import '+('StrictPayload' if mode=='strict' else 'LightPayload')
            proof=content.index('  by decide')
            content[proof]='  '+mode+'Implies (B := basis'+lbl+') (by rfl)\n    (by decide +kernel : '+mode+'Payload spec'+lbl+' data'+lbl+' payload'+lbl+' basis'+lbl+' = true)'
            content.insert(proof-1,f'def basis{lbl} : BasisTable := '+lean_list([bases[i] for i in range(len(bases))]))
        elif mode == 'fast':
            content[0]='import FastPayload'
            proof=content.index('  by decide')
            content[proof]='  fastImplies (by decide +kernel : fastPayload spec'+lbl+' data'+lbl+' payload'+lbl+' = true)'
        (out/f'Payload{lbl}.lean').write_text('\n'.join(content)+'\n')
        header.append(f'import Payload{lbl}')
        recordsOut.append(f'  ⟨"{name}", spec{lbl}, data{lbl}, payload{lbl}, ok{lbl}, payloadOK{lbl}⟩')
    assert total==Counter(nodes=11579,forks=647,slots=15106,
                          **{'child-basis':47474,'terminal-image':10097,
                             'terminal-nonzero-image':203,'terminal-properness':632})
    end=['namespace NineAdapter','open NineDag','structure VerifiedPayload where',
      '  id : String','  chartSpec : ImageSpec','  original : Dag','  payload : Payload',
      '  dagChecked : checkDag original = true',
      '  payloadChecked : checkPayload chartSpec original payload = true',
      'def verifiedPayloadAtlas : List VerifiedPayload := [', ',\n'.join(recordsOut),']',
      'set_option maxRecDepth 20000','set_option maxHeartbeats 0',
      'theorem payloadChartCount : verifiedPayloadAtlas.length = 150 := by decide',
      'def originalInitialRows (m : Int) : List Row :=',
      '  if m == 3 then [[0,0,3,0],[0,0,0,3]] else [[0,0,9]]',
      'theorem payloadRootBases : verifiedPayloadAtlas.all (fun C =>',
      '    (C.payload[0]?.map Evidence.basis) == some (originalInitialRows C.chartSpec.modulus)) = true :=',
      '  by decide +kernel',
      'theorem payloadRootBasisAt (C : VerifiedPayload) (hC : C ∈ verifiedPayloadAtlas) :',
      '    (C.payload[0]?.map Evidence.basis) = some (originalInitialRows C.chartSpec.modulus) :=',
      '  beq_iff_eq.mp (List.all_eq_true.mp payloadRootBases C hC)',
      '#print axioms payloadRootBases',
      '#print axioms payloadRootBasisAt',
      '#print axioms payloadChartCount','end NineAdapter']
    (out/'FullPayload.lean').write_text('\n'.join(header+end)+'\n')
    print('PASS exact witness-to-raw-slot renderer',len(RAW),dict(total))
if __name__=='__main__':
    main(Path(sys.argv[1]),Path(sys.argv[2]),sys.argv[3] if len(sys.argv)>3 else "slow")
