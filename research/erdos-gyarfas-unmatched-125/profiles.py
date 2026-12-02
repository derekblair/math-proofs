from windows import allowed, solve
A=allowed(26); B=allowed(30)
assert A==allowed(27)==allowed(28)
assert B==allowed(29)
assert B==A+[28]
assert len(A)==16 and len(B)==17
M=[set(Y) for X,Y in solve(26,30)]
P=sorted({tuple(sorted(Y)) for Y in M if 28 in Y and not any(Y<Z for Z in M)})
assert len(M)==10 and P==[
 (4,6,15,16,17,18,19,20,21,22,23,25,28),
 (7,12,14,15,16,21,23,25,28),
 (7,14,15,16,17,18,21,23,25,28)]
for y in P: print("MAX",*y)
