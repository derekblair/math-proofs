"""Emit checked dispatch from graph membership to the individual exception proofs."""
import sys
scopes = {
    0: (6,7,8), 1: (6,7,8), 2: (6,7), 286: (6,),
    557: (6,7,8), 690: (6,7,8), 691: (6,7,8), 704: (6,7,8),
    1717: (6,7,8), 1772: (6,7), 1821: (6,), 1860: (6,7,8),
    2342: (6,), 2571: (6,), 2621: (6,7), 2625: (6,7),
}
args = sys.argv[1:]
fragment = None
if '--fragment' in args:
    i = args.index('--fragment')
    fragment = sorted({int(x) for x in args[i+1].split(',')})
    del args[i:i+2]
    assert fragment and all(x in scopes for x in fragment)
caps = list(map(int,args)) or [6,7,8]
print('namespace C8Skeleton.ContactMask\nopen Finset Ports\nset_option maxHeartbeats 2500000')
for cap in caps:
    part = {6:'six',7:'seven',8:'eight'}[cap]
    selected = [i for i,cs in scopes.items() if cap in cs and (fragment is None or i in fragment)]
    if not selected:
        continue
    names = [({0:'hairy4Chart',286:'forced286Chart'}.get(i)
              or f'Early{i}Cap{cap}.chart') for i in selected]
    literal = '[' + ', '.join(names) + ']'
    membership = f'fullRoutingBank.{part}' if fragment is None else literal
    stem = f'fullRouting{cap}' if fragment is None else ('fragment'+str(cap)+'Rows'+'_'.join(map(str,selected)))
    target = 23 if cap==6 else 7*cap-21
    print(f'''theorem {stem}_sound {{V : Type}} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c : Fin 8 ↪ V) (g : Graph)
    (amb : ∀ i j : Fin 8, adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ i : Fin 4, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (maximum : ∀ N : Finset (V × V), C8MaxMatching.IsMatching H.Adj N → N.card ≤ 4)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 8)
    (cap : ∀ v, G.degree v ≤ {cap})
    (route : g ∈ {membership}) :
    H.edgeFinset.card ≤ {target} := by''')
    if fragment is None:
        print(f'  change g ∈ {literal} at route')
    print('  simp only [List.mem_cons, List.not_mem_nil, or_false] at route')
    print('  rcases route with '+ ' | '.join('hit' for _ in names))
    for i in selected:
        print('  · subst g')
        if i==0:
            print(f'    exact (hairy4_upper G H c amb hpair sub strong maximum free {cap} cap (by decide)).trans (by decide)')
        elif i==286:
            print('    exact forced286Upper G H c amb hpair sub strong cover free cap')
        else:
            print(f'    exact Early{i}Cap{cap}.upper G H c amb hpair sub strong maximum cover free cap')
    print(f'#print axioms {stem}_sound')
print('end C8Skeleton.ContactMask')
