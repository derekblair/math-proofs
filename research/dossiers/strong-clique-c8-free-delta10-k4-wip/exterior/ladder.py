# LADDER (native, Neon review pending): upper bounds on edges of C8-free graphs with NO 7-set spanning >= 18 edges
# ("dense-free"), using only Lean-available tools: weak pancyclicity (e > n^2/4 => circumference <= 7), Erdős–Gallai
# (circumference <= 7 => e <= 7(n-1)/2), Dirac (2-connected, min deg d => cycle >= min(n,2d)), D8 (8 vertices, min deg >= 4
# => C8), Lemma B (9 vertices, >= 24 edges => K7, i.e. dense), vertex deletion (keeps C8-free and dense-free).
# U[n]: bound for all dense-free C8-free n-vertex graphs; Uc[n]: same with circumference <= 7.
import itertools
N=16
U={}; Uc={}
for n in range(0,8):
    U[n]=Uc[n]=min(n*(n-1)//2,17 if n==7 else 99)
def comb(n,tab):
    # max over splits: disconnected (a+b=n, a,b>=1) or cut vertex (a+b=n+1, a,b>=2)
    best=0
    for a in range(1,n):
        best=max(best,tab[a]+tab[n-a])
    for a in range(2,n):
        b=n+1-a
        if 2<=b<n: best=max(best,tab[a]+tab[b])
    return best
for n in range(8,N):
    # circumference <= 7 world
    eg=7*(n-1)//2
    # 2-connected: Dirac => min deg <= 3 (since n>=8, 2d>=8 would give a cycle >= 8 > 7)
    two=Uc[n-1]+3
    Uc[n]=min(eg,max(comb(n,Uc),two))
    # general: e > n^2/4 => circumference <= 7 => <= Uc[n]; else e <= n^2/4. Also peeling: min deg d <= n-5
    # (deleting n-8 vertices of a graph with min deg >= n-4 leaves min deg >= 4 on 8 vertices: D8)
    peel=max(U[n-1]+d for d in range(0,n-4))
    # min deg d also satisfies d <= 2e/n: e <= U[n-1]+d with n*d <= 2e  -> e <= U[n-1]+floor(2e/n); iterate
    e=peel
    while True:
        d=min(n-5,(2*e)//n)
        if U[n-1]+d>=e: break
        e-=1
    pe=e
    U[n]=min(pe,max(n*n//4,Uc[n]))
    if n==8: U[n]=min(U[n],U[7]+3)  # D8: 8 vertices min deg >= 4 => C8, so min deg <= 3
    if n==9: U[n]=min(U[n],23)       # Lemma B
print('n  U(dense-free)  Uc(circ<=7, dense-free)')
for n in range(1,N): print(n,U[n],Uc[n])
