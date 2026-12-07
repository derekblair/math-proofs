# My own check of the P_0 Gram values (Lemma R8.3a) and of the 6-reg/ Moore core, using sympy exact arithmetic.
import itertools, sympy as sp
pairs=list(itertools.combinations(range(6),2))
B=sp.Matrix(6,15,lambda i,e: 1 if i in pairs[e] else 0)
P0=sp.eye(15)-B.T*(B*B.T).inv()*B
def off(S): return sp.Matrix(15,1,lambda e,_: 1 if set(pairs[e])<=set(S) else 0)
ip=lambda a,b: 2*(a.T*b)[0]   # Frobenius on symmetric zero-diag = 2*sum_{i<j}
for k in range(7):
    vals=set(ip(P0*off(S),P0*off(S)) for S in itertools.combinations(range(6),k)); print("|S|=",k,"norm^2",vals)
S=(0,1,2); T=(0,1,3); print("Z_a.Z_b",ip(P0*off(S),P0*off(T)), " P0 1_S vs 1_Sc equal:", P0*off(S)==P0*off((3,4,5)))
Q=[(0,1),(0,1),(0,2),(2,3)]; print("E_Q gram", [ip(P0*off(Q[0]),P0*off(q)) for q in Q[1:]])
# Check the formula ||P0 D||^2 = 2 sum d^2 - 1/2 sum R^2 + S^2/5 on a random D.
import random; d=[sp.Rational(random.randint(-9,9)) for _ in range(15)]; D=sp.Matrix(15,1,d)
R=[sum(d[e] for e in range(15) if i in pairs[e]) for i in range(6)]
print("formula ok:", sp.simplify(ip(P0*D,P0*D)-(2*sum(x*x for x in d)-sp.Rational(1,2)*sum(r*r for r in R)+sum(d)**2/5))==0)
