// Neon brainstorm/plan, not a proof; native review pending
/* Calibration & Delta=9 sizing for:
 * (A) Big34_9 2-level individualisation search (big9/README.md spec) at (D=10, EMIN=20) vs (D=9, EMIN=19,18,17,16)
 * (B) 7-vertex Q-list completeness tree (PROOF §U spec) at (D=10, E=13..17) vs (D=9, E=10..16)
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/* ==================== PART A: Big34_9 2-level individualisation ==================== */
#define N9 9
#define P9 36

static int pu9[P9], pv9[P9], pid9[N9][N9];
static uint64_t inc9[N9];

static void init9(void) {
    int k = 0;
    for (int i = 0; i < N9; i++) {
        inc9[i] = 0;
        for (int j = 0; j < N9; j++) pid9[i][j] = -1;
    }
    for (int i = 0; i < N9; i++)
        for (int j = i + 1; j < N9; j++) {
            pu9[k] = i; pv9[k] = j;
            pid9[i][j] = pid9[j][i] = k;
            inc9[i] |= (1ULL << k);
            inc9[j] |= (1ULL << k);
            k++;
        }
}

static inline int popc64(uint64_t x) { return __builtin_popcountll(x); }
static inline int popc32(uint32_t x) { return __builtin_popcount(x); }

/* Check if adj9 has a 7-edge (8-vertex) simple path u..v */
static int has_p7_9(const int adj[N9], int u, int v) {
    /* iterative DFS */
    int st_x[64], st_m[64], st_d[64], sp = 0;
    st_x[sp] = u; st_m[sp] = (1 << u); st_d[sp] = 0; sp++;
    while (sp > 0) {
        sp--;
        int x = st_x[sp], m = st_m[sp], d = st_d[sp];
        if (d == 6) {
            if ((adj[x] >> v) & 1) return 1;
            continue;
        }
        int rem = adj[x] & ~m & ~(1 << v);
        while (rem) {
            int lsb = rem & -rem;
            int y = __builtin_ctz(lsb);
            rem ^= lsb;
            st_x[sp] = y; st_m[sp] = m | lsb; st_d[sp] = d + 1; sp++;
        }
    }
    return 0;
}

/* Compute P7 and P6 endpoint adjacency masks for N-vertex graph adj[] */
static void compute_p67(int N, const int *adj, int *p6, int *p7) {
    for (int i = 0; i < N; i++) { p6[i] = 0; p7[i] = 0; }
    int st_x[128], st_m[128], st_d[128];
    for (int s = 0; s < N; s++) {
        int sp = 0;
        st_x[sp] = s; st_m[sp] = (1 << s); st_d[sp] = 1; sp++;
        while (sp > 0) {
            sp--;
            int x = st_x[sp], m = st_m[sp], d = st_d[sp];
            if (d == 6) {
                p6[s] |= (1 << x);
                int rem = adj[x] & ~m;
                p7[s] |= rem;
                continue;
            }
            int rem = adj[x] & ~m;
            while (rem) {
                int lsb = rem & -rem;
                int y = __builtin_ctz(lsb);
                rem ^= lsb;
                st_x[sp] = y; st_m[sp] = m | lsb; st_d[sp] = d + 1; sp++;
            }
        }
    }
}

/* Fast QH check on N-vertex graph with included edges A (bitmask over edges):
 * Returns 1 if QH closes (no admissible pair AND 3*A_max < min_need_34 or A_max < mreq).
 * For Big34_9: need is 6*A + degsum <= 2*(target) -> at D=10: 6*a + degsum <= 92 (since |C| <= 3 + 3a + e <= 49 => 3a + e <= 46 => 6a + 2e <= 92).
 * Wait: at D=9: |C| <= 3 + 3a + e <= 42 => 3a + e <= 39 => 6a + 2e <= 78!
 * More accurately, e <= 22 (since C8-free dense-free), and 3a + e <= 39 -> since e is at most 22 (and at least sum_lb/2, wait:
 * actually e(g) can be UP TO max_degsum/2 = (sum maxdeg)/2! Wait in big9/README.md line 15:
 * "6a + sum D' <= 92" where D'_v is the upper bound on deg(v) at the node!
 * Wait: at D=9, 3a + e <= 39 <=> 6a + 2e <= 78, so `6a + sum_D_ub <= 78` is UP-CLOSED in A and valid for EVERY completion!)
 */
static int qh_closed_9(const int adj[N9], int sum_D_ub, int rhs) {
    int p6[N9], p7[N9];
    compute_p67(N9, adj, p6, p7);
    /* Enumerate P7-free subsets */
    int free_s[512], nfree = 0, amax = 0;
    int st_v[64], st_c[64], st_b[64], sp = 0;
    st_v[sp] = 0; st_c[sp] = 0; st_b[sp] = 0; sp++;
    while (sp > 0) {
        sp--;
        int v = st_v[sp], c = st_c[sp], b = st_b[sp];
        free_s[nfree++] = c;
        int pc = popc32(c);
        if (pc > amax) amax = pc;
        for (int u = v; u < N9; u++) {
            if (!((b >> u) & 1)) {
                st_v[sp] = u + 1; st_c[sp] = c | (1 << u); st_b[sp] = b | p7[u]; sp++;
            }
        }
    }
    if (6 * amax + sum_D_ub > rhs) return 0;
    /* Check if any admissible pair (S, T) covers all included edges in adj */
    int p6_of[512];
    for (int i = 0; i < nfree; i++) {
        int nb = 0, tmp = free_s[i];
        while (tmp) { int lsb = tmp & -tmp; nb |= p6[__builtin_ctz(lsb)]; tmp ^= lsb; }
        p6_of[i] = nb;
    }
    /* Edge list of included edges */
    int eu[36], ev[36], ne = 0;
    for (int i = 0; i < N9; i++)
        for (int j = i + 1; j < N9; j++)
            if ((adj[i] >> j) & 1) { eu[ne] = i; ev[ne] = j; ne++; }
    for (int i = 0; i < nfree; i++) {
        int S = free_s[i], nbS = p6_of[i];
        for (int j = i; j < nfree; j++) {
            int T = free_s[j];
            if (T & nbS) continue;
            int U = S | T, cov = 1;
            for (int e = 0; e < ne; e++) {
                if (!(((U >> eu[e]) & 1) || ((U >> ev[e]) & 1))) { cov = 0; break; }
            }
            if (cov) return 0; /* admissible pair exists */
        }
    }
    return 1;
}

/* Global stats for Big34_9 run */
static long long g_nodes, g_leaves, g_qh_leaves, g_sum_leaves, g_deg_leaves, g_surv, g_forbids;
static int g_emin, g_dmax, g_rhs;
static long long g_node_cap;
static int g_aborted;
static int g_ge_pairs[64][2], g_nge;

static void dfs9(uint64_t A, uint64_t F) {
    if (g_aborted) return;
    g_nodes++;
    if (g_nodes > g_node_cap) { g_aborted = 1; return; }

    int adj[N9] = {0};
    int dlo[N9], dhi[N9];
    for (int v = 0; v < N9; v++) {
        dlo[v] = popc64(A & inc9[v]);
        dhi[v] = (N9 - 1) - popc64(F & inc9[v]);
        if (dhi[v] > g_dmax) dhi[v] = g_dmax;
    }
    /* Propagate ge degree bounds: d(u) >= d(v) => dhi[v] <= dhi[u] and dlo[u] >= dlo[v] */
    int ch = 1;
    while (ch) {
        ch = 0;
        for (int i = 0; i < g_nge; i++) {
            int u = g_ge_pairs[i][0], v = g_ge_pairs[i][1];
            if (dhi[v] > dhi[u]) { dhi[v] = dhi[u]; ch = 1; }
            if (dlo[u] < dlo[v]) { dlo[u] = dlo[v]; ch = 1; }
        }
    }
    for (int v = 0; v < N9; v++) {
        if (dlo[v] > dhi[v]) { g_leaves++; g_deg_leaves++; return; }
    }
    int sum_dhi = 0;
    for (int v = 0; v < N9; v++) sum_dhi += dhi[v];
    if (sum_dhi < 2 * g_emin) { g_leaves++; g_sum_leaves++; return; }

    /* Build adj from A and propagate C8 forbids */
    for (int p = 0; p < P9; p++) {
        if ((A >> p) & 1ULL) { adj[pu9[p]] |= (1 << pv9[p]); adj[pv9[p]] |= (1 << pu9[p]); }
    }
    uint64_t undec = ((1ULL << P9) - 1ULL) ^ (A | F);
    uint64_t tmp = undec;
    int added_forb = 0;
    while (tmp) {
        int p = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        if (has_p7_9(adj, pu9[p], pv9[p])) {
            F |= (1ULL << p);
            g_forbids++;
            added_forb = 1;
        }
    }
    if (added_forb) {
        for (int v = 0; v < N9; v++) {
            int dh = (N9 - 1) - popc64(F & inc9[v]);
            if (dh < dhi[v]) dhi[v] = dh;
        }
        ch = 1;
        while (ch) {
            ch = 0;
            for (int i = 0; i < g_nge; i++) {
                int u = g_ge_pairs[i][0], v = g_ge_pairs[i][1];
                if (dhi[v] > dhi[u]) { dhi[v] = dhi[u]; ch = 1; }
                if (dlo[u] < dlo[v]) { dlo[u] = dlo[v]; ch = 1; }
            }
        }
        for (int v = 0; v < N9; v++) {
            if (dlo[v] > dhi[v]) { g_leaves++; g_deg_leaves++; return; }
        }
        sum_dhi = 0;
        for (int v = 0; v < N9; v++) sum_dhi += dhi[v];
        if (sum_dhi < 2 * g_emin) { g_leaves++; g_sum_leaves++; return; }
    }

    /* Check up-closed QH leaf once enough edges are present (e.g. >= 10) */
    int ea = popc64(A);
    if (ea >= 10 && qh_closed_9(adj, sum_dhi, g_rhs)) {
        g_leaves++; g_qh_leaves++; return;
    }

    undec = ((1ULL << P9) - 1ULL) ^ (A | F);
    if (undec == 0) {
        /* Complete graph survivor */
        g_leaves++; g_surv++; return;
    }

    /* Pick next undecided pair: lowest index (or max degree endpoints) */
    int pick = __builtin_ctzll(undec);
    dfs9(A | (1ULL << pick), F);
    dfs9(A, F | (1ULL << pick));
}

static void run_big34_9(int dmax, int emin, int rhs, long long node_cap) {
    g_nodes = g_leaves = g_qh_leaves = g_sum_leaves = g_deg_leaves = g_surv = g_forbids = 0;
    g_emin = emin; g_dmax = dmax; g_rhs = rhs; g_node_cap = node_cap; g_aborted = 0;
    int roots = 0;
    /* 120 roots (d0, k1, k2): 1 <= d0 <= 8, 0 <= k1 <= d0-1, 0 <= k2 <= 8-d0 */
    for (int d0 = 1; d0 <= 8; d0++) {
        if (d0 > dmax) continue;
        for (int k1 = 0; k1 <= d0 - 1; k1++) {
            for (int k2 = 0; k2 <= 8 - d0; k2++) {
                if (1 + k1 + k2 > d0) continue; /* deg(v1) <= deg(v0) */
                roots++;
                /* Cells: {0}, {1}, C2 = [2 .. 2+k1-1] (N0 cap N1), C3 = [2+k1 .. d0] (N0\N1\{1}),
                 * C4 = [d0+1 .. d0+k2] (N1\N0\{0}), C5 = [d0+k2+1 .. 8] (rest) */
                uint64_t A = 0, F = 0;
                /* 0 adj to 1..d0, non-adj to d0+1..8 */
                for (int v = 1; v <= d0; v++) A |= (1ULL << pid9[0][v]);
                for (int v = d0 + 1; v < N9; v++) F |= (1ULL << pid9[0][v]);
                /* 1 adj to C2 and C4, non-adj to C3 and C5 */
                for (int v = 2; v < 2 + k1; v++) A |= (1ULL << pid9[1][v]);
                for (int v = 2 + k1; v <= d0; v++) F |= (1ULL << pid9[1][v]);
                for (int v = d0 + 1; v <= d0 + k2; v++) A |= (1ULL << pid9[1][v]);
                for (int v = d0 + k2 + 1; v < N9; v++) F |= (1ULL << pid9[1][v]);

                /* Build ge constraints: 0 >= all; 1 >= N0\{1}; within each cell descending */
                g_nge = 0;
                for (int v = 1; v < N9; v++) { g_ge_pairs[g_nge][0] = 0; g_ge_pairs[g_nge][1] = v; g_nge++; }
                for (int v = 2; v <= d0; v++) { g_ge_pairs[g_nge][0] = 1; g_ge_pairs[g_nge][1] = v; g_nge++; }
                int cstarts[4] = {2, 2 + k1, d0 + 1, d0 + k2 + 1};
                int cends[4]   = {2 + k1, d0 + 1, d0 + k2 + 1, N9};
                for (int c = 0; c < 4; c++) {
                    for (int v = cstarts[c]; v + 1 < cends[c]; v++) {
                        g_ge_pairs[g_nge][0] = v; g_ge_pairs[g_nge][1] = v + 1; g_nge++;
                    }
                }
                dfs9(A, F);
                if (g_aborted) break;
            }
            if (g_aborted) break;
        }
        if (g_aborted) break;
    }
    printf("Big34_9 (D=%d, e>=%d, 6a+2e<=%d): %s roots=%d nodes=%lld leaves=%lld (qh=%lld sum=%lld deg=%lld surv=%lld) forbids=%lld\n",
           dmax, emin, rhs, g_aborted ? "HIT_CAP" : "DONE", roots,
           g_nodes, g_leaves, g_qh_leaves, g_sum_leaves, g_deg_leaves, g_surv, g_forbids);
    fflush(stdout);
}

/* ==================== PART B: 7-vertex Q-list tree (PROOF §U / q43tree) ==================== */
#define N7 7
#define P7 21
static int pu7[P7], pv7[P7];
static uint32_t inc7[N7];
static void init7(void) {
    int k = 0;
    for (int i = 0; i < N7; i++) inc7[i] = 0;
    for (int i = 0; i < N7; i++)
        for (int j = i + 1; j < N7; j++) {
            pu7[k] = i; pv7[k] = j;
            inc7[i] |= (1U << k); inc7[j] |= (1U << k);
            k++;
        }
}

static int qh_closed_7(uint32_t A, int mreq) {
    int adj[N7] = {0};
    for (int p = 0; p < P7; p++)
        if ((A >> p) & 1U) { adj[pu7[p]] |= (1 << pv7[p]); adj[pv7[p]] |= (1 << pu7[p]); }
    int p6[N7], p7[N7];
    compute_p67(N7, adj, p6, p7);
    int free_s[128], nfree = 0, amax = 0;
    int st_v[32], st_c[32], st_b[32], sp = 0;
    st_v[sp] = 0; st_c[sp] = 0; st_b[sp] = 0; sp++;
    while (sp > 0) {
        sp--;
        int v = st_v[sp], c = st_c[sp], b = st_b[sp];
        free_s[nfree++] = c;
        int pc = popc32(c);
        if (pc > amax) amax = pc;
        for (int u = v; u < N7; u++)
            if (!((b >> u) & 1)) {
                st_v[sp] = u + 1; st_c[sp] = c | (1 << u); st_b[sp] = b | p7[u]; sp++;
            }
    }
    if (amax >= mreq) return 0;
    int p6_of[128];
    for (int i = 0; i < nfree; i++) {
        int nb = 0, tmp = free_s[i];
        while (tmp) { int lsb = tmp & -tmp; nb |= p6[__builtin_ctz(lsb)]; tmp ^= lsb; }
        p6_of[i] = nb;
    }
    int eu[21], ev[21], ne = 0;
    for (int p = 0; p < P7; p++) if ((A >> p) & 1U) { eu[ne] = pu7[p]; ev[ne] = pv7[p]; ne++; }
    for (int i = 0; i < nfree; i++) {
        int S = free_s[i], nbS = p6_of[i];
        for (int j = i; j < nfree; j++) {
            int T = free_s[j];
            if (T & nbS) continue;
            int U = S | T, cov = 1;
            for (int e = 0; e < ne; e++)
                if (!(((U >> eu[e]) & 1) || ((U >> ev[e]) & 1))) { cov = 0; break; }
            if (cov) return 0;
        }
    }
    return 1;
}

static long long q7_nodes, q7_qh, q7_cnt, q7_deg, q7_surv;
static int q7_E, q7_mreq;

static void dfs7(int idx, uint32_t A, uint32_t F) {
    q7_nodes++;
    int ea = popc32(A);
    int rem = P7 - idx;
    if (ea > q7_E || ea + rem < q7_E) { q7_cnt++; return; }
    /* Degree sorting check: non-increasing deg(0) >= deg(1) >= ... >= deg(6) */
    int dlo[N7], dhi[N7];
    for (int v = 0; v < N7; v++) {
        dlo[v] = popc32(A & inc7[v]);
        dhi[v] = (N7 - 1) - popc32(F & inc7[v]);
    }
    for (int i = 0; i < N7; i++)
        for (int j = i + 1; j < N7; j++)
            if (dhi[i] < dlo[j]) { q7_deg++; return; }
    if (ea >= 9 && qh_closed_7(A, q7_mreq)) { q7_qh++; return; }
    if (idx == P7) {
        if (ea == q7_E) {
            /* exclude isolated vertex (6v Q) */
            if (dlo[6] > 0) q7_surv++;
        }
        return;
    }
    dfs7(idx + 1, A | (1U << idx), F);
    dfs7(idx + 1, A, F | (1U << idx));
}

int main(void) {
    init9();
    init7();
    printf("=== PART A: Big34_9 Search Tree Scaling (2-level individualisation) ===\n");
    run_big34_9(10, 20, 92, 5000000); /* Calibration: K4D10 (big9/README.md: 34,498 nodes, 17,309 leaves) */
    run_big34_9( 9, 20, 78, 5000000);
    run_big34_9( 9, 19, 78, 5000000);
    run_big34_9( 9, 18, 78, 5000000);
    run_big34_9( 9, 17, 78, 5000000);
    run_big34_9( 9, 16, 78, 5000000);

    printf("\n=== PART B: (4,3) 7-vertex Q-list completeness tree (q43tree style) ===\n");
    /* D=10 calibration: Mreq = [9,8,8,7,7] for E=13..17 */
    int e10[5] = {13,14,15,16,17}, m10[5] = {9,8,8,7,7};
    long long tot10 = 0;
    for (int i = 0; i < 5; i++) {
        q7_nodes = q7_qh = q7_cnt = q7_deg = q7_surv = 0;
        q7_E = e10[i]; q7_mreq = m10[i];
        dfs7(0, 0, 0);
        tot10 += q7_nodes;
        printf("  D=10 E=%2d (mreq=%d): nodes=%7lld qh=%6lld cnt=%6lld deg=%6lld surv(7v)=%4lld\n",
               q7_E, q7_mreq, q7_nodes, q7_qh, q7_cnt, q7_deg, q7_surv);
    }
    printf("  D=10 TOTAL nodes (E=13..17) = %lld\n", tot10);

    /* D=9: compute Mreq(E) = min over ext4-open m of max(m); approx [9,8,8,7,7,6,6,5] -> let's test realistic D=9 mreq!
     * Wait: at D=9, need for F=empty is 37-E, so max(m) >= ceil((37-E)/4):
     * E=10: 27/4 -> 7 (actually for F=empty? cap is 6! So F!=empty, let's check exact Mreq:
     * for E=10: sum cap = 24+2|F|, need = 27+|F|, so |F|>=3 -> max(m) >= 8 (check!);
     * Wait let's use exact conservative Mreq: E=10:8, 11:8, 12:7, 13:7, 14:6, 15:6, 16:6, 17:5 */
    int e9[8] = {10,11,12,13,14,15,16,17}, m9[8] = {8,7,7,6,6,6,6,5};
    long long tot9 = 0;
    for (int i = 0; i < 8; i++) {
        q7_nodes = q7_qh = q7_cnt = q7_deg = q7_surv = 0;
        q7_E = e9[i]; q7_mreq = m9[i];
        dfs7(0, 0, 0);
        tot9 += q7_nodes;
        printf("  D=9  E=%2d (mreq=%d): nodes=%7lld qh=%6lld cnt=%6lld deg=%6lld surv(7v)=%4lld\n",
               q7_E, q7_mreq, q7_nodes, q7_qh, q7_cnt, q7_deg, q7_surv);
    }
    printf("  D=9  TOTAL nodes (E=10..17) = %lld\n", tot9);
    return 0;
}
