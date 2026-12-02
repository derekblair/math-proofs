from itertools import combinations_with_replacement
from scout3 import D

S=[tuple(map(int,line.split()[:4])) for line in open('SUPPORT_OFFSET2.txt')]
def hit(X,k,j):
    return any(D(sum(t)+j) for t in combinations_with_replacement(X,k))
# S+2 is already required in these domains. 2S and 2S+2
# follow from S and S+1 respectively.
cuts=[
    [(3,j) for j in range(3)],
    [(3,j) for j in range(4)],
    [(3,j) for j in range(4)]+[(2,3)]+[(4,j) for j in range(5)]
]
R=[[X for X in S if all(hit(X,k,j) for k,j in checks)] for checks in cuts]
assert list(map(len,R))==[41,21,3]
assert R[2]==[(14,15,16,32),(14,15,16,33),(14,15,17,32)]
print('Stronger comparison budgets alone give 402 -> 41 (3h−1), 21 (3h), 3 (4h+1) profiles.')
