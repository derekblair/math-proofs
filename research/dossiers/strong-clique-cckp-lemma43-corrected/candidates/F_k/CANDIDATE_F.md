# Candidate (unverified in Lean; independent python check only): F_{k,k-1,2k-2} beats the conjectured strong-clique bound at Delta=2k-2 by k-2
Source: OUT1CR critique finding F10 (STRC6/LARGE_DELTA_OUTLINE_CRITIQUE.md), re-checked independently here (check_F.py, output check_F.out).
Construction (k >= 3, Delta = 2k-2): A independent, |A| = k-1; W clique, |W| = 2; X independent, |X| = 2k-4; A complete to W and to X;
k-2 pendant leaves at each vertex of W. |V| = 5k-7, |E| = 2(k-1) + (k-1)(2k-4) + 1 + 2(k-2) = 2k^2-2k-1.
Hand argument: deg(a in A) = 2 + 2k-4 = 2k-2; deg(w in W) = (k-1) + 1 + (k-2) = 2k-2; deg(x) = k-1; leaves 1. Every two edges are
strongly adjacent (each edge has an endpoint in A or W; A-vertices are adjacent to all of W and X, W is a clique adjacent to all of A).
Cycles: leaves are on no cycle; V\A minus leaves = W u X induces a single edge, so a cycle alternates between A-vertices and segments
of length <= 2 of W u X, at most one segment being the W-edge: length <= 2(k-1)+1 = 2k-1 < 2k. So F has no cycle of length >= 2k.
Conjectured bound (2k-1)(Delta-k+1) = 2k^2-3k+1; G_k (Part A, PR #148) gives +1; F gives +(k-2) (k=3: ties G_3 at 11).
Python brute force (k=3..6 full longest-cycle search, k=7 structure only): see check_F.out.
