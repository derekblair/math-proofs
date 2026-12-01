import hashlib,json,pathlib,sys
src=pathlib.Path(sys.argv[1]); out=pathlib.Path(sys.argv[2])
data=src.read_bytes()
assert hashlib.sha256(data).hexdigest()=='aa10b8f0a87592a85635faa532097cfdefcbf3b4a6e53a3cda69993d6fe14fbc'
rows=[json.loads(line) for line in data.splitlines()]
assert len(rows)==106
def li(l): return '['+','.join(str(x) for x in l)+']'
def vec(rows):return '!['+',\n    '.join(rows)+']'
def fmt(r):
 n=r['n']; marked=set(r['marks']); ports=[dict(x) for x in r['ports']]
 assert set(marked)<=set(range(n))
 assert all(sorted(set(x))==x and len(x)<=3 and i not in x and all(i in r['adj'][j] for j in x) for i,x in enumerate(r['adj']))
 assert all((not v in marked and all(x==0 for x in p.values())) or (v in marked and len(set(p.values()))==len(p)) for v,p in enumerate(ports))
 assert all(set(p)==set(r['adj'][v]) for v,p in enumerate(ports))
 assert r['prior_marks']==[v for v in r['marks'] if v<r['prior_n']]
 assert all(set(p)<=set(r['adj'][v]) for v,p in enumerate(r['prior_adj']))
 assert set(r['new_marks'])==marked-set(r['prior_marks'])
 assert len(r['face_sets'][-1])==r['face_size']
 assert len(marked&set(r['face_sets'][-1]))==r['face_marks']
 assert all(list(sorted(pair)) in list(map(sorted,r['attachment_edges'])) for pair in r['directed_seams'])
 W=r['lift']; t=r['target']
 assert len(W)==t and len(set(map(tuple,W)))==t and t in (8,16,32)
 for (x,a),(y,b) in zip(W,W[1:]+W[:1]):
  assert x==y and x in marked and a!=b or y in r['adj'][x] and ports[x][y]==a and ports[y][x]==b
 return f'{{ n := {n}, adj := {vec([li(x) for x in r["adj"]])},\n    marked := {li(r["marks"])}, ports := {vec(["["+",".join(f"({y},{p})" for y,p in row)+"]" for row in r["ports"]])},\n    exponent := {t.bit_length()-1}, witness := ['+','.join(f'({x},{p})' for x,p in W)+'] }'
chunks=[rows[i:i+8] for i in range(0,len(rows),8)]
for i,rs in enumerate(chunks):
 p=out/f'NNBatch{i:02d}.lean'
 p.write_text('import ExplicitBatch\nnamespace TriangleLift.Reflection.Batch\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 30000\n'+f'\ndef rows{i:02d} : List Case := [\n'+',\n'.join(fmt(r) for r in rs)+f'\n]\ntheorem checked{i:02d} : rows{i:02d}.all acceptCase = true := by decide\nend TriangleLift.Reflection.Batch\n')
ns=list(range(len(chunks)))
(out/'NNBatchAll.lean').write_text(''.join(f'import NNBatch{i:02d}\n' for i in ns)+'namespace TriangleLift.Reflection.Batch\n'+
 'def rows : List Case := '+' ++ '.join(f'rows{i:02d}' for i in ns)+'\n'+
 'theorem all_checked : rows.all acceptCase = true := by\n  simp only [rows, List.all_append, '+', '.join(f'checked{i:02d}' for i in ns)+', Bool.and_self]\n'+
 'theorem exact_count : rows.length=106 := by rfl\n'+
 'theorem all_covered : ∀ c ∈ rows, Covered c := batch_sound rows all_checked\n#print axioms all_covered\nend TriangleLift.Reflection.Batch\n')
print('verified deterministic data and emitted',len(chunks),'chunks, 106 rows')

