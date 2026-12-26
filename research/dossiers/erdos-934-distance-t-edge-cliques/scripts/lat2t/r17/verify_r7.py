#!/usr/bin/env python3
"""Exact and numerical verification suite for Task R7 (gaps (P) and (D))."""
from fractions import Fraction as F
import math
import random
import networkx as nx
import numpy as np

random.seed(26)


def exact_nb_walks(A, k):
    n = A.shape[0]
    D = np.diag(A.sum(axis=1))
    I = np.eye(n)
    W = [I, A.copy()]
    if k >= 2:
        W.append(A @ A - D)
    for m in range(3, k + 1):
        W.append(A @ W[m - 1] - (D - I) @ W[m - 2])
    return W


def cheb_q(A, Delta, k):
    n = A.shape[0]
    I = np.eye(n)
    q = [I, A.copy()]
    if k >= 2:
        q.append(A @ A - Delta * I)
    for m in range(3, k + 1):
        q.append(A @ q[m - 1] - (Delta - 1) * q[m - 2])
    return q


def cheb_U(A, Delta, k):
    n = A.shape[0]
    I = np.eye(n)
    U = [I, A.copy()]
    for m in range(2, k + 1):
        U.append(A @ U[m - 1] - (Delta - 1) * U[m - 2])
    return U


def compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for x in range(total + 1):
        for rest in compositions(total - x, parts - 1):
            yield (x,) + rest


def main():
    total_checks = 0
    total_viol = 0

    # 1. Exact Green's function identity & Neumann series for Delta_k (k=2..6)
    max_green_err = 0.0
    max_neumann_err = 0.0
    wb_viol = 0
    wb_checks = 0
    for trial in range(40):
        n = random.randint(8, 20)
        p = random.uniform(0.15, 0.45)
        G = nx.gnp_random_graph(n, p, seed=1000 + trial)
        A = nx.to_numpy_array(G)
        Delta = max(int(A.sum(axis=1).max()), 4)
        Lam = Delta * np.eye(n) - np.diag(A.sum(axis=1))
        kmax = 6
        W = exact_nb_walks(A, kmax)
        q = cheb_q(A, Delta, kmax)
        U = cheb_U(A, Delta, kmax)
        V = [sum(W[j - 2 * m] for m in range(j // 2 + 1)) for j in range(kmax + 1)]
        for k in range(2, kmax + 1):
            Dk = q[k] - W[k]
            green = -sum(U[j] @ Lam @ W[k - 2 - j] for j in range(k - 1))
            max_green_err = max(max_green_err, float(np.max(np.abs(Dk - green))))
            total_checks += 1
            if np.max(np.abs(Dk - green)) > 1e-6:
                total_viol += 1
            if trial < 15:
                neumann = np.zeros_like(Dk)
                for s in range(1, k // 2 + 1):
                    sign = -1.0 if s % 2 == 1 else 1.0
                    for comp in compositions(k - 2 * s, s + 1):
                        M = V[comp[0]] @ Lam
                        for idx in range(1, s):
                            M = M @ V[comp[idx]] @ Lam
                        M = M @ W[comp[s]]
                        neumann += sign * M
                max_neumann_err = max(max_neumann_err, float(np.max(np.abs(Dk - neumann))))
                total_checks += 1
                if np.max(np.abs(Dk - neumann)) > 1e-6:
                    total_viol += 1
        Dmax = float(np.max(W[kmax]))
        for b in range(kmax + 1):
            wb_checks += 1
            total_checks += 1
            if float(np.max(W[b])) > 2 * Dmax + 1 + 1e-9:
                wb_viol += 1
                total_viol += 1

    print(f"[1] Green identity max err: {max_green_err:.2e}; Neumann series max err: {max_neumann_err:.2e}")
    print(f"[2] Universal W_b <= 2*Dmax + 1: {wb_checks} checks, {wb_viol} violations")

    # 2. Entrywise W_a W_b <= sum_r Delta^r W_{a+b-2r}
    prod_checks = 0
    prod_viol = 0
    for trial in range(30):
        G = nx.gnp_random_graph(14, 0.35, seed=2000 + trial)
        A = nx.to_numpy_array(G)
        Delta = max(int(A.sum(axis=1).max()), 4)
        W = exact_nb_walks(A, 6)
        for a in range(4):
            for b in range(4):
                if a + b > 6:
                    continue
                lhs = W[a] @ W[b]
                rhs = sum((Delta ** r) * W[a + b - 2 * r] for r in range(min(a, b) + 1))
                prod_checks += 1
                total_checks += 1
                if np.min(rhs - lhs) < -1e-9:
                    prod_viol += 1
                    total_viol += 1
    print(f"[3] Entrywise W_a W_b bound: {prod_checks} checks, {prod_viol} violations")

    # 3. Regime D1 (local/global girth >= 2t-5, arbitrary zeta)
    d1_checks = 0
    d1_viol = 0
    d1_max_ratio = 0.0
    base_graphs = [
        ("Petersen", nx.petersen_graph(), 5),
        ("Heawood", nx.heawood_graph(), 6),
        ("Pappus", nx.pappus_graph(), 6),
        ("Desargues", nx.desargues_graph(), 6),
    ]
    for name, baseG, g in base_graphs:
        for del_frac in [0.0, 0.1, 0.25, 0.5]:
            G = baseG.copy()
            edges = list(G.edges())
            random.shuffle(edges)
            G.remove_edges_from(edges[: int(len(edges) * del_frac)])
            A = nx.to_numpy_array(G)
            degs = A.sum(axis=1)
            for Delta in [4, 5, 6]:
                if degs.max() > Delta:
                    continue
                zeta = 1.0 - degs / Delta
                sum_z2 = float(np.sum(zeta ** 2))
                for t in [4, 5]:
                    if g < 2 * t - 5:
                        continue
                    W = exact_nb_walks(A, t - 1)
                    q = cheb_q(A, Delta, t - 1)
                    Dk = q[t - 1] - W[t - 1]
                    lhs = float(np.sum(Dk ** 2))
                    rhs = (((t - 2) * (t - 1)) / 2.0) ** 2 * (Delta ** (t - 1)) * sum_z2
                    d1_checks += 1
                    total_checks += 1
                    if lhs > rhs + 1e-6:
                        d1_viol += 1
                        total_viol += 1
                    if rhs > 0:
                        d1_max_ratio = max(d1_max_ratio, lhs / rhs)
    for trial in range(30):
        G = nx.random_labeled_tree(random.randint(15, 45), seed=3000 + trial)
        A = nx.to_numpy_array(G)
        degs = A.sum(axis=1)
        Delta = max(int(degs.max()), 4)
        zeta = 1.0 - degs / Delta
        sum_z2 = float(np.sum(zeta ** 2))
        for t in [4, 5, 6]:
            W = exact_nb_walks(A, t - 1)
            q = cheb_q(A, Delta, t - 1)
            Dk = q[t - 1] - W[t - 1]
            lhs = float(np.sum(Dk ** 2))
            rhs = (((t - 2) * (t - 1)) / 2.0) ** 2 * (Delta ** (t - 1)) * sum_z2
            d1_checks += 1
            total_checks += 1
            if lhs > rhs + 1e-6:
                d1_viol += 1
                total_viol += 1
            if rhs > 0:
                d1_max_ratio = max(d1_max_ratio, lhs / rhs)
    print(f"[4] Regime D1 (girth >= 2t-5): {d1_checks} checks, {d1_viol} violations, max lhs/rhs={d1_max_ratio:.6f}")

    # 4. W_a Lambda W_b lemma (girth 3 random graphs, D_max bound)
    wab_checks = 0
    wab_viol = 0
    wab_max = 0.0
    for trial in range(80):
        G = nx.gnp_random_graph(random.randint(10, 22), random.uniform(0.15, 0.45), seed=4000 + trial)
        A = nx.to_numpy_array(G)
        degs = A.sum(axis=1)
        Delta = max(int(degs.max()), 4)
        zeta = 1.0 - degs / Delta
        Lam = np.diag(zeta * Delta)
        sum_z2 = float(np.sum(zeta ** 2))
        t = 6
        W = exact_nb_walks(A, t - 1)
        Dmax = float(np.max(W[t - 1]))
        for a in range(t - 2):
            b = t - 3 - a
            M = W[a] @ Lam @ W[b]
            lhs = float(np.sum(M ** 2))
            rhs = (a + 1) * (b + 1) * (2 * Dmax + 1) * (Delta ** (a + b + 2)) * sum_z2
            wab_checks += 1
            total_checks += 1
            if lhs > rhs + 1e-6:
                wab_viol += 1
                total_viol += 1
            if rhs > 0:
                wab_max = max(wab_max, lhs / rhs)
    print(f"[5] W_a Lambda W_b lemma (girth 3, t=6): {wab_checks} checks, {wab_viol} violations, max lhs/rhs={wab_max:.6f}")

    # 5. Regime D2 (girth 3, global zeta_max <= 2/t^3)
    d2_checks = 0
    d2_viol = 0
    d2_max = 0.0
    for trial in range(15):
        G = nx.random_regular_graph(40, 50, seed=5000 + trial)
        edges = list(G.edges())
        random.shuffle(edges)
        used = set()
        for u, v in edges:
            if u not in used and v not in used:
                G.remove_edge(u, v)
                used.add(u)
                used.add(v)
                if len(used) >= 20:
                    break
        A = nx.to_numpy_array(G)
        Delta = 40
        degs = A.sum(axis=1)
        zeta = 1.0 - degs / Delta
        assert float(np.max(zeta)) <= 2.0 / (4 ** 3)
        sum_z2 = float(np.sum(zeta ** 2))
        t = 4
        W = exact_nb_walks(A, t - 1)
        q = cheb_q(A, Delta, t - 1)
        Dk = q[t - 1] - W[t - 1]
        Dmax = float(np.max(W[t - 1]))
        lhs = float(np.sum(Dk ** 2))
        rhs = ((math.e - 1.0) ** 2) * (t ** 6) * (2 * Dmax + 1) * (Delta ** (t - 1)) * sum_z2
        d2_checks += 1
        total_checks += 1
        if lhs > rhs + 1e-6:
            d2_viol += 1
            total_viol += 1
        d2_max = max(d2_max, lhs / rhs)
    print(f"[6] Regime D2 (girth 3, zeta_max<=2/t^3, t=4): {d2_checks} checks, {d2_viol} violations, max lhs/rhs={d2_max:.6e}")

    # 6. K_{Delta/2, Delta/2} blowup without girth or Dmax
    for Delta in [10, 20, 40]:
        d = Delta // 2
        G = nx.complete_bipartite_graph(d, d)
        A = nx.to_numpy_array(G)
        t = 5
        W = exact_nb_walks(A, t - 1)
        q = cheb_q(A, Delta, t - 1)
        Dk = q[t - 1] - W[t - 1]
        fn2 = float(np.sum(Dk ** 2))
        print(f"[7] K_{{{d},{d}}} blowup (Delta={Delta}, t=5): ||Delta_4||_F^2 / (Delta^4 sum z^2) = {fn2 / (Delta**4 * (2*d*0.25)):.2f}")

    # 7. Exact rational exponent checks for gap (P)
    assert F(10, 9) - F(14, 15) == F(8, 45)
    assert F(10, 9) - F(20, 21) == F(10, 63)
    for num in range(1, 10):
        th = F(num, 30)
        assert F(10, 3 * (3 - th)) > 1
    print(f"[8] Exact rational exponent assertions passed. TOTAL checks={total_checks}, violations={total_viol}")
    assert total_viol == 0


if __name__ == "__main__":
    main()
