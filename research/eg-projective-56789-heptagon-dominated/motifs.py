from itertools import product
# Literal types: B=B0, P=P0, H=H0, Q=P1.
word6='BBBBBB'
runs=[('P'+'B'*n+'P'+t,e) for n in range(2,6) for t,e in [('H',10*n+5),('Q',2)]]
split=[('PBBPBBPBB',43),('PBBPBBBBB',331),('PBBBPBBBB',331)]
motifs=[(word6,307),*runs,*split]
assert len({x for x,e in motifs})==12
