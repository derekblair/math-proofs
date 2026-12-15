"""Synthetic accounting only, no cryptographic implementation or third-party access."""
from fractions import Fraction

N, S = 64, 56
ID, SIG = 16, 3309
OLD_CT, OLD_PK = 1088, 1184
M, DIM, QW, UW = 7, 256, 25, 11
B = M * DIM * UW // 8
P = DIM // 8
A = M * M * DIM * QW // 8
PK = M * DIM * QW // 8

def helpers(errors, exposed=4):
    degree = S - 2 * errors
    residual = degree - exposed
    width = (256 + residual - 1) // residual
    return degree, width, ((N - degree) * width + 7) // 8

assert [helpers(e) for e in (12, 13, 14)] == [(32, 10, 40), (30, 10, 43), (28, 11, 50)]
H = helpers(12)[2]
old = N * OLD_CT + ID + SIG + H
new = B + N * P + ID + SIG + H
old_setup, new_setup = N * OLD_PK, A + N * PK
assert (B, P, A, PK, old, new) == (2464, 32, 39200, 5600, 72997, 7877)
assert (old_setup, new_setup) == (75776, 397600)
assert tuple(round(v, 2) for v in [Fraction(B+N*P, 1024), Fraction(B+P, 1024),
                                      Fraction(N*PK, 1024)]) == (Fraction(441,100), Fraction(244,100), 350)
assert [r for r in range(1000) if new_setup + r*new < old_setup + r*old] == list(range(5,1000))
network_old = old + S * OLD_CT
def network_new(copies):
    return new + S * P + copies * B
assert [c for c in range(1,S+1) if network_new(c) < network_old] == list(range(1,51))
assert (network_old, network_new(S), network_new(1)) == (133925,147653,12133)
for e in range(12,15):
    print("e / coefficient dimension / row bits / helper bytes:", e, *helpers(e))
print("header, dependent, full raw setup matrix, individual public key:", B,P,A,PK)
print("canonical bytes:", old,new, "saved:", old-new)
print("setup:", old_setup,new_setup, "strict crossover:", 5)
print("last-hop baseline / separate unicast / one shared header:",network_old,network_new(S),network_new(1))
print("last-hop header copies with strict advantage: 1..50")
