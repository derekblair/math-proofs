# LADDER2 (native, Neon review pending). Uses Lemma D2C(n), 8 <= n <= 14: a 2-connected graph on n vertices with min degree
# >= 4 contains a C8 (Dirac: cycle >= 8; length 8 is a C8; length 9..n is excluded by Lemma CH(n), certificates
# cert_chord_n.json replayed by verifychord.py).  Hence a C8-free dense-free graph on n in [8,14] vertices is disconnected,
# has a cut vertex, or has a vertex of degree <= 3:  U2(n) = max(split bounds, U2(n-1) + 3).
U={n:(min(n*(n-1)//2,17 if n==7 else 10**9)) for n in range(0,8)}
how={}
for n in range(8,15):
    c=[]
    for a in range(1,n): c.append((U[a]+U[n-a],f'disc {a}+{n-a}'))
    for a in range(2,n):
        b=n+1-a
        if 2<=b<n and a<=b: c.append((U[a]+U[b],f'cut {a}+{b}'))
    c.append((U[n-1]+3,'deg<=3'))
    U[n]=max(x for x,_ in c); how[n]=[s for x,s in c if x==U[n]]
    print(n,U[n],how[n])
print('(2,5): 11 vertices, e=30: attained only by',how[11],'-> both sides K6 sharing the cut vertex = K6.K6;',
      'deg<=3 gives',U[10]+3)
print('(1,6): 13 vertices: U2(13) =',U[13],'< 40')
print('(0,7): 15 vertices, 50 <= e: delete a min-degree vertex (deg <= floor(2e/15)); remaining >= e - floor(2e/15) >=',
      min(e-(2*e)//15 for e in range(50,106)),'> U2(14) =',U[14])
print('(0,7): 14 vertices, e >= 50 > U2(14) =',U[14])
