from itertools import combinations
print('''import BridgeFinal
set_option linter.unusedSimpArgs false
namespace OrderTwoFullSlits
open OrderTwoRecover OrderTwoSlit

theorem planted_actual_C32 {F : Type} (A V : Rev F) (phase : Nat → F)
    (stepA : ∀ k < 16, A.run (phase k) = phase (k+1))
    (stepV : V.run (phase 0) = phase 16)
    (sep : ∀ i j, i ≤ 16 → j ≤ 16 → i ≠ j → phase i ≠ phase j) :
    FullCycle A A V 32 := by''')
S=[('L',1,0),('R',1,1),('L',0,1)]
for i in range(2,17):
    S.append(('R',0,i))
    if i<16: S.append(('L',0,i))
assert len(S)==32
enc=lambda v:f'({v[0]} {str(bool(v[1])).lower()} (phase {v[2]}))'
for i,(a,b) in enumerate(zip(S,S[1:]+S[:1])):
    if i==0: body='rw [← stepA 0 (by decide)]; exact .marked1 _'
    elif i==1: body='exact .inv (.cross0 _)'
    elif i==31: body='rw [← stepV]; exact .inv (.crossV _)'
    elif a[0]=='L': body=f'rw [← stepA {a[2]} (by decide)]; exact .marked0 _'
    else: body='exact .inv (.idEdge _ _)'
    print(f'  have e{i} : EdgeFull A A V {enc(a)} {enc(b)} := by {body}')
hs=[]
for i,j in combinations(range(32),2):
    a,b=S[i],S[j]
    if a[:2]==b[:2]:
        nm=f'h{i}_{j}'; hs.append(nm)
        print(f'  have {nm} : phase {a[2]} ≠ phase {b[2]} := sep _ _ (by decide) (by decide) (by decide)')
print(f'  refine ⟨{enc(S[0])}, [{",".join(enc(v) for v in S[1:])}], rfl, ?_, ?_⟩')
print('  · simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq,'+','.join(hs)+']')
print('  · exact '+''.join(f'.step e{i} (' for i in range(31))+'.edge e31'+')'*31)
print('''#print axioms planted_actual_C32
end OrderTwoFullSlits''')
