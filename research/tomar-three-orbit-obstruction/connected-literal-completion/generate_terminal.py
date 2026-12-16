import json
X=json.load(open('TERMINALS1.json'))
assert len(X)==2 and all(x['counts']==[1,1] and x['common']==1 for x in X)
p=lambda n:'['+', '.join(map(str,n))+']'
with open('Terminal.lean','w')as f:
 f.write('import Init\nnamespace ConnectedTerminal\n')
 f.write('def conflict : List (List Nat × List Nat) := ['+', '.join(
   '('+p(a)+', '+p(b)+')'for z in X for a,b in z['conflicts'])+']\n')
 f.write('''
theorem repeated_pair_is_60_74 :
    conflict.length=2 ∧ (conflict.all fun (a,b) => a.filter b.contains == [60,74]) = true := by decide
#print axioms repeated_pair_is_60_74
end ConnectedTerminal
''')
