import itertools
from collections import deque

def closure(n, m, S):
    """Exact Power Contamination closure under rules (a)-(h) of arXiv:2509.12756v3."""
    grid = [[False] * m for _ in range(n)]
    q = deque()
    for r, c in S:
        if not grid[r][c]:
            grid[r][c] = True
            q.append((r, c))

    def can_contaminate(i, j):
        if grid[i][j]:
            return False
        # (a) (i-1,j-1) and (i+1,j+1)
        if 0 < i < n - 1 and 0 < j < m - 1:
            if grid[i-1][j-1] and grid[i+1][j+1]:
                return True
            # (b) (i+1,j-1) and (i-1,j+1)
            if grid[i+1][j-1] and grid[i-1][j+1]:
                return True
        # (c) (i-1,j) and (i+1,j)
        if 0 < i < n - 1 and grid[i-1][j] and grid[i+1][j]:
            return True
        # (d) (i,j-1) and (i,j+1)
        if 0 < j < m - 1 and grid[i][j-1] and grid[i][j+1]:
            return True
        # (e)-(h) perpendicular VN neighbours
        up = (i > 0 and grid[i-1][j])
        dn = (i < n - 1 and grid[i+1][j])
        lf = (j > 0 and grid[i][j-1])
        rt = (j < m - 1 and grid[i][j+1])
        if (up or dn) and (lf or rt):
            return True
        return False

    # Initial scan of Moore neighbourhood of S
    cand = set()
    for r, c in S:
        for dr in (-1, 0, 1):
            for dc in (-1, 0, 1):
                nr, nc = r + dr, c + dc
                if 0 <= nr < n and 0 <= nc < m and not grid[nr][nc]:
                    cand.add((nr, nc))
    cq = deque(cand)
    in_cq = set(cand)
    while cq:
        i, j = cq.popleft()
        in_cq.discard((i, j))
        if can_contaminate(i, j):
            grid[i][j] = True
            for dr in (-1, 0, 1):
                for dc in (-1, 0, 1):
                    nr, nc = i + dr, j + dc
                    if 0 <= nr < n and 0 <= nc < m and not grid[nr][nc] and (nr, nc) not in in_cq:
                        cq.append((nr, nc))
                        in_cq.add((nr, nc))

    return {(i, j) for i in range(n) for j in range(m) if grid[i][j]}


def check_theorem_A():
    print("=== Checking Theorem A (exhaustive over all subsets of G(2, m)) ===")
    for m in range(1, 8):
        mismatches = 0
        min_size = 999
        min_sets = []
        for mask in range(1 << (2 * m)):
            S = set()
            cols = [set() for _ in range(m)]
            for j in range(m):
                if (mask >> (2 * j)) & 1:
                    S.add((0, j))
                    cols[j].add(0)
                if (mask >> (2 * j + 1)) & 1:
                    S.add((1, j))
                    cols[j].add(1)
            full = (len(closure(2, m, S)) == 2 * m)
            # Theorem A conditions:
            c1 = bool(cols[0]) and bool(cols[m - 1])
            c2 = all(bool(cols[j]) or bool(cols[j + 1]) for j in range(m - 1))
            c3 = any(len(c) == 2 for c in cols) or any(
                len(cols[j]) == 1 and len(cols[j + 1]) == 1 and cols[j] != cols[j + 1]
                for j in range(m - 1)
            )
            pred = c1 and c2 and c3
            if full != pred:
                mismatches += 1
            if full:
                sz = len(S)
                if sz < min_size:
                    min_size = sz
                    min_sets = [S]
                elif sz == min_size:
                    min_sets.append(S)
        # Check formula
        if m >= 2:
            if m % 2 == 1:
                k = (m - 1) // 2
                expected = (k + 1) * (3 * k + 2) * (2 ** (k - 1))
                # Also check e=k vs e=k-1 breakdown
                e_k = sum(1 for S in min_sets if sum(1 for j in range(m) if not any((r, j) in S for r in (0, 1))) == k)
                e_km1 = sum(1 for S in min_sets if sum(1 for j in range(m) if not any((r, j) in S for r in (0, 1))) == k - 1)
                print(f"m={m} (k={k}): mismatches={mismatches}, gamma={min_size}, alpha={len(min_sets)} (expected {expected}), e=k:{e_k} (exp {(k+1)*2**k}), e=k-1:{e_km1} (exp {3*k*(k+1)*2**(k-1)})")
                assert mismatches == 0 and len(min_sets) == expected
            else:
                k = m // 2
                expected = k * (2 ** k)
                print(f"m={m} (2k, k={k}): mismatches={mismatches}, gamma={min_size}, alpha={len(min_sets)} (expected {expected})")
                assert mismatches == 0 and len(min_sets) == expected
        else:
            print(f"m={m}: mismatches={mismatches}, gamma={min_size}, alpha={len(min_sets)}")


def avoids_2413_3142(perm):
    n = len(perm)
    for a in range(n):
        pa = perm[a]
        for b in range(a + 1, n):
            pb = perm[b]
            if pb > pa:
                # look for 2413: pa < pc? no: pc < pa < pd < pb
                for c in range(b + 1, n):
                    pc = perm[c]
                    if pc < pa:
                        for d in range(c + 1, n):
                            pd = perm[d]
                            if pa < pd < pb:
                                return False
            else:
                # pb < pa; look for 3142: pb < pd < pa < pc
                for c in range(b + 1, n):
                    pc = perm[c]
                    if pc > pa:
                        for d in range(c + 1, n):
                            pd = perm[d]
                            if pb < pd < pa:
                                return False
    return True


def is_separable_tree(perm):
    """Direct check of constructibility via oplus / ominus."""
    n = len(perm)
    if n <= 1:
        return True
    # Normalize to 0..n-1
    vals = sorted(perm)
    p = [vals.index(x) for x in perm]
    # Try splitting into prefix [0..i-1] and suffix [i..n-1]
    for i in range(1, n):
        left = p[:i]
        right = p[i:]
        if max(left) < min(right) or min(left) > max(right):
            if is_separable_tree(left) and is_separable_tree(right):
                return True
    return False


def merge_procedure(boxes):
    """Run the merge procedure from PROOF.md."""
    F = list(boxes)  # each box is (r0, r1, c0, c1)
    def dist_inf(A, B):
        dr = max(0, A[0] - B[1], B[0] - A[1])
        dc = max(0, A[2] - B[3], B[2] - A[3])
        return max(dr, dc)
    while True:
        merged = False
        for i in range(len(F)):
            for j in range(i + 1, len(F)):
                if dist_inf(F[i], F[j]) <= 2:
                    A, B = F[i], F[j]
                    M = (min(A[0], B[0]), max(A[1], B[1]), min(A[2], B[2]), max(A[3], B[3]))
                    F.pop(j)
                    F.pop(i)
                    F.append(M)
                    merged = True
                    break
            if merged:
                break
        if not merged:
            return F


def check_theorem_B():
    print("\n=== Checking Theorem B (permutations of length k+1 on G(2k+1, 2k+1)) ===")
    schroder = [1, 2, 6, 22, 90, 394, 1806]
    for k in range(6):
        n = 2 * k + 1
        cnt_contam = 0
        cnt_sep = 0
        cnt_avoid = 0
        cnt_merge = 0
        mismatches = 0
        for perm in itertools.permutations(range(k + 1)):
            S = {(2 * perm[j], 2 * j) for j in range(k + 1)}
            contam = (len(closure(n, n, S)) == n * n)
            sep = is_separable_tree(perm)
            avoid = avoids_2413_3142(perm)
            F = merge_procedure([(r, r, c, c) for r, c in S])
            merged_all = (len(F) == 1 and F[0] == (0, n - 1, 0, n - 1))
            if not (contam == sep == avoid == merged_all):
                mismatches += 1
                print(f"MISMATCH at k={k}, perm={perm}: contam={contam}, sep={sep}, avoid={avoid}, merged={merged_all}")
            cnt_contam += contam
            cnt_sep += sep
            cnt_avoid += avoid
            cnt_merge += merged_all
        print(f"k={k} (G({n},{n})): contam={cnt_contam}, sep={cnt_sep}, avoid={cnt_avoid}, merge={cnt_merge}, expected r_{k}={schroder[k]}, mismatches={mismatches}")
        assert mismatches == 0 and cnt_contam == schroder[k]


def check_corollary_L_exhaustive():
    print("\n=== Checking Corollary L exhaustively on G(3,3) and G(5,5) ===")
    for k in (1, 2):
        n = 2 * k + 1
        cells = [(r, c) for r in range(n) for c in range(n)]
        contam_sets = []
        for S in itertools.combinations(cells, k + 1):
            if len(closure(n, n, S)) == n * n:
                contam_sets.append(S)
                # Check it is of the form {(2*pi(j), 2*j)}
                rows = sorted(r for r, c in S)
                cols = sorted(c for r, c in S)
                assert rows == list(range(0, n, 2)), f"Bad rows: {S}"
                assert cols == list(range(0, n, 2)), f"Bad cols: {S}"
        print(f"G({n},{n}), size {k+1}: {len(contam_sets)} optimal sets, all of permutation form.")


def check_convex_counterexample():
    print("\n=== Checking Lemma S convexity counterexample ===")
    # Triangle/diamond B = {(i,j) in G(3,3) : i + j >= 1} is convex in R^2 intersect Z^2
    # Wait: u = (0,0) is outside B, yet v=(0,1) and w=(1,0) are in B and contaminate u by rule (g)!
    B = {(i, j) for i in range(3) for j in range(3) if i + j >= 1}
    cl = closure(3, 3, B)
    print(f"B = {{(i,j): i+j>=1}} (convex): |B|={len(B)}, |C(B)|={len(cl)}, (0,0) in C(B): {(0,0) in cl}")


if __name__ == "__main__":
    check_theorem_A()
    check_theorem_B()
    check_corollary_L_exhaustive()
    check_convex_counterexample()
