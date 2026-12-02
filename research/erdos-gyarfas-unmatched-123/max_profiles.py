from windows import solve
M=[set(y) for x,y in solve(25,29)]
assert len(M)==10 and all(28 in y for y in M)
P=sorted({tuple(sorted(y)) for y in M if not any(y<z for z in M)})
assert len(P)==3
with open('maximalB.txt','w') as f:
    for y in P: print(*y,file=f)
