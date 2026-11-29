"""Emit a typed proof DAG for an audited matching-four row and cap."""
from itertools import combinations
from pathlib import Path
import json
import sys

row,cap=map(int,sys.argv[3:])
scope=next(x for x in json.loads(Path(sys.argv[2]).read_text()) if x[:2]==[row,cap])
_,_,T,root,nodes=scope
g=list(map(int,Path(sys.argv[1]).read_text().splitlines()[row].split(';')[0].split()[2:]))
bound=23 if cap==6 else 7*cap-21
def bits(m,N=8): return [i for i in range(N) if m>>i&1]
def s(m): return '{'+','.join(map(str,bits(m)))+'}'
def path(i,j):
    def go(v,rest,n,seq):
        if n==1:return seq+[j] if g[v]>>j&1 else None
        for u in sorted(rest):
            if g[v]>>u&1 and (p:=go(u,rest-{u},n-1,seq+[u])):return p
    return go(i,set(range(8))-{i,j},6,[i])
P=[(i,j,sum(a<<(4*q) for q,a in enumerate([8]+t)))
   for i,j in combinations(range(8),2) if (t:=path(i,j))]
def dom(S):return '['+', '.join(s(T[i][0]) for i in bits(S,len(T)))+']'

print(f'''namespace C8Skeleton.ContactMask.Early{row}Cap{cap}
open C8Skeleton.ContactMask
open Finset Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 30000
abbrev M := Finset (Fin 8)
def chart : Graph := {g}''')
print('def paths : List (ContactPath 4) := ['+', '.join(f'⟨{i},{j},{w}⟩' for i,j,w in P)+']')
print('theorem len : chart.length = 8 := by decide +kernel')
print('theorem high : ∀ i : Fin 8, adj chart i.val 8 = false ∧ adj chart i.val 9 = false := by decide +kernel')
for n,(S,tag,data) in enumerate(nodes):
    print(f'def domain{n} : List M := {dom(S)}')
    if tag in ('dual','charged'):
        a,b=data[:2]
        print(f'def price{n} (i : Fin 8) : ℕ := (if i ∈ ({s(a)} : M) then 1 else 0) + (if i ∈ ({s(b) if b else "∅"} : M) then 1 else 0)')
    elif tag=='split':
        i,absent,present,pairs=data
        print(f'def pivot{n} : M := {s(T[i][0])}')
        print(f'def bans{n} : List (M × Nat) := ['+', '.join(f'({s(T[j][0])},{w})' for j,w in pairs)+']')
        print(f'theorem absent{n} : domain{n}.filter (fun t => decide (t ≠ pivot{n})) = domain{absent} := by decide +kernel')
        print(f'theorem present{n} : domain{n}.filter (fun t => decide (t ∉ bans{n}.map Prod.fst)) = domain{present} := by decide +kernel')
print(f'''
section
variable {{V : Type}} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
  [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 8 ↪ V)
  (amb : ∀ i j : Fin 8, adj chart i.val j.val = true ↔ G.Adj (c i) (c j))
  (hpair : ∀ i : Fin 4, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
  (sub : H ≤ G) (strong : StrongEdges G H)
  (maximum : ∀ N : Finset (V × V), C8MaxMatching.IsMatching H.Adj N → N.card ≤ 4)
  (cover : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
  (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 8)
  (cap : ∀ v, G.degree v ≤ {cap})
''')
print('include amb hpair sub strong maximum cover free cap')
for n,(S,tag,data) in enumerate(nodes):
    print(f'''theorem visit{n} (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain{n}) :
    H.edgeFinset.card ≤ {bound} := by''')
    if tag=='paired':
        print(f'''  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum {cap} {bound}
    cap domain{n} (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)''')
    elif tag=='dual':
        print(f'''  refine bound_from_contact_dual (k := 4) chart c amb hpair sub strong cover {cap} {bound} cap
    domain{n} (fun x off used => covered _ ⟨x,off,used,rfl⟩) price{n} ?_ (by decide +kernel)
  have chk : domain{n}.all (fun s => decide ((potential (k := 4) chart s).card ≤
    ∑ i, if i ∈ s then price{n} i else 0)) = true := by decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp chk s hs)''')
    elif tag=='charged':
        a,b,ds=data
        assert len(ds)==1
        j,q,w=ds[0]; t=s(T[j][0])
        print(f'''  let flag : M := {t}
  refine bound_from_one_exception (k := 4) chart c amb hpair sub strong cover {cap} {bound} {q}
    cap domain{n} [flag] (fun x off used => covered _ ⟨x,off,used,rfl⟩) ?_
    price{n} ?_ (by decide +kernel)
  · intro x y ox oy hx hy
    exact pair_contact_cut (k := 4) len high c ox oy amb free flag flag
      (List.mem_singleton.mp hx) (List.mem_singleton.mp hy) {w} (by decide +kernel)
  · have chk : domain{n}.all (fun s => decide ((potential (k := 4) chart s).card ≤
        (∑ i, if i ∈ s then price{n} i else 0) + (if s ∈ [flag] then {q} else 0))) = true := by
      decide +kernel
    exact fun s hs => of_decide_eq_true (List.all_eq_true.mp chk s hs)''')
    elif tag=='split':
        i,a,b,pairs=data
        print(f'''  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain{n} pivot{n} bans{n}
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent{n}] at cut
    exact visit{a} G H c amb hpair sub strong maximum cover free cap cut
  · rw [present{n}] at cut
    exact visit{b} G H c amb hpair sub strong maximum cover free cap cut''')
    else:
        assert (row,cap,tag)==(286,6,'forced')
        print('  exact forced286Upper G H c amb hpair sub strong cover free cap')
print(f'''
theorem upper : H.edgeFinset.card ≤ {bound} := by
  have zero : OutsideZero (k := 4) chart := by decide +kernel
  have covered := bank_of_paths (k := 4) chart c len amb zero hpair sub strong free {cap} cap
    paths domain{root} (by decide +kernel) (by decide +kernel)
  exact visit{root} G H c amb hpair sub strong maximum cover free cap covered

#print axioms upper
end
end C8Skeleton.ContactMask.Early{row}Cap{cap}''')
