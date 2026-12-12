import json
from itertools import combinations
S=json.load(open('TERMINAL.json'))
def fmt(x):
 if isinstance(x,list):return '['+', '.join(map(fmt,x))+']'
 return str(x)
def b0(q):return '('+', '.join(map(str,q))+')'
ce=[]
for a,b in combinations(range(3),2):
 K=[]
 for i,R in enumerate(S[a]):
  J=[]
  for j,Q in enumerate(S[b]):
   c,d,e=next((c,d,x)for c,A in enumerate(R)for d,B in enumerate(Q)if len(x:=sorted(set(A)&set(B)))>=2)
   J.append((c,d,e[0],e[1]))
  K.append(J)
 ce.append(K)
with open('Terminal.lean','w')as f:
 f.write('set_option maxRecDepth 10000\nset_option maxHeartbeats 4000000\nnamespace SplitPairTerminal\n')
 f.write('def res : List (List (List (List Nat))) := '+fmt(S)+'\n')
 f.write('def conflicts : List (List (List (Nat × Nat × Nat × Nat))) := ['+
         ', '.join('['+', '.join('['+', '.join(map(b0,row))+']'for row in block)+']'for block in ce)+']\n')
 f.write(open('terminal_tmpl.lean').read())
 for k,(a,b) in enumerate(combinations(range(3),2)):
  names=[]
  for i in range(len(S[a])):
   name=f'pair{k}_row{i}'
   names.append(name)
   f.write(f'theorem {name} : checkRow {a} {b} {k} {i} = true := by decide\n')
  f.write(f'theorem cross{k} : check {a} {b} {k} = true := by\n')
  f.write(f'  change {fmt(list(range(len(S[a]))))}.all (checkRow {a} {b} {k}) = true\n')
  f.write('  simp ['+', '.join(names)+']\n')
 f.write("""
theorem every_cross_selection_repeats_two_blocks : (check 0 1 0 && check 0 2 1 && check 1 2 2) = true := by
  simp [cross0, cross1, cross2]
#print axioms the_three_resolution_counts
#print axioms every_cross_selection_repeats_two_blocks
end SplitPairTerminal
""")
