# VERIFY-346 — verification of PR #346 (restricted 1/3–2/3: chain plus induced disjoint 2+2)

- **Lane:** `math-verify-346` (verify + PDF), 2026-12-09, machine `nibbles` (Linux x86-64, 16 cores)
- **Worktree:** `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-346`, detached HEAD at `a190f24b5751993bbd942202403220f30ac5ba46` (PR head; not switched, nothing committed or pushed)
- **PR (read-only `gh pr view 346`):** "Restricted 1/3–2/3: chain plus induced disjoint 2+2", OPEN, **draft**, head ref `cleveland/poset-disjoint-two-pairs-20261208`, base `master` (merge-base `c8cec2d7c635ef5e67f8679d77d8278278858c02`), +151/−0, three added files: `README.md`, `census.cpp`, `full.log`

## Verdict: **FAIL** at the verified-proof + PDF bar

| Bar component | Result | Reason |
|---|---|---|
| Lean proof verified | **FAIL** | No Lean statement or proof of the headline theorem, or of any ingredient, exists. The dossier and PR contain **0** `.lean` files, and the dossier's own status line says "No Lean verification is claimed." Under the brief, a headline theorem with no Lean statement is FAIL even if the ingredients verify. |
| Paper PDF made | PASS | `paper.pdf` built from `paper.tex`: 9 pages, 111,107 bytes, byte-reproducible (details below). |

The following ingredient results are informational only and **do not change the verdict**:

- **Written reduction (README §1–§4).** Checked line by line, and a complete version is written out in `paper.tex`. I found no mathematical gap. The minor presentational issues are listed under the fidelity notes.
- **Census replay.** The dossier's `census.cpp` compiles with 0 diagnostics. Its run exits 0, and its output is **byte-identical** to `full.log`.
- **Independent recomputation.** I wrote a new program (lattice-path DP, with the profile universe generated from the constraint predicate). It reproduces every one of the 18 shard rows exactly, with 0 unresolved. It also agrees with the README's inclusion–exclusion formula on e(P) and on all four cross numerators for **every one** of the 34,051,800 profiles.
- **Brute force.** I enumerated every linear extension for all 29,568 normalized profiles with n ≤ 7 (posets of at most 11 elements). Every count matches the README formulas, and every profile has a balanced pair.

**What passing would need:** a Lean formalization of Theorem 1.1. That means formalizing the gap encoding, the probabilistic cutoff (L_q ≤ 17), the ordinal-sum normalization, and the profile universe, plus a kernel-checkable census of 34,051,800 profiles with no `native_decide`, since the axiom bar forbids it. Nothing in this PR starts on that work.

## 1. Scope — the exact theorem claimed (README "Statement")

Let P be a finite poset whose ground set is the disjoint union of:

- a chain A, possibly empty and of unbounded length; and
- Q = {b1 < b2, c1 < c2}, which induces 2+2 in P. Every b_i is incomparable with every c_j even after transitive closure.

Relations between A and Q are otherwise arbitrary. **Claim:** P has a pair x, y with 1/3 ≤ Pr[x ≺ y] ≤ 2/3 (inclusive) in a uniform random linear extension.

Scope, stated honestly:

- **Restricted class.** The class is a chain plus exactly four elements forming an induced 2+2. It is **not** all width-three posets, not any broader class, and not the 1/3–2/3 conjecture. The README says the same.
- **Computer-assisted.** The proof is a written finite reduction plus an exhaustive C++ census. There is no proof certificate.
- **Status.** The README calls the dossier a "draft". It also says "No Lean verification is claimed" and makes no priority claim.
- **Unbounded class, honestly reduced.** The class itself is unbounded (|A| is arbitrary). The reduction to finitely many profiles is a proof step, not a restriction of the claim: no hypothesis bounds |A|.

## 2. Lean build — commands and exit codes

The PR ships no Lean code, so there was nothing to fresh-build. I removed no oleans, because none exist for these modules. Mathlib was not touched.

```
$ find research/dossiers/poset-disjoint-two-pairs -type f -name '*.lean' | wc -l
0                                   # exit 0
$ git diff --name-only HEAD~1 HEAD -- '*.lean' '*.olean' 'lakefile*' 'lean-toolchain' | wc -l
0
$ find research/dossiers/poset-disjoint-two-pairs -type f | sort      # (before this lane's files)
research/dossiers/poset-disjoint-two-pairs/census.cpp
research/dossiers/poset-disjoint-two-pairs/full.log
research/dossiers/poset-disjoint-two-pairs/README.md
```

**Lean modules built: 0.** For the record, the repository pin is `lean/lean-toolchain` = `leanprover/lean4:v4.35.0`, and that toolchain is installed under `~/.elan/toolchains`. It was not exercised, because there is nothing to build.

**Repo-wide search for any Lean statement of this theorem:**

```
$ grep -rIl -i -E 'linear ?extension|LinearExtension|one_third|1/3.?2/3|balanced pair|balancedPair|twoPlusTwo|two_plus_two' --include='*.lean' . | grep -v '/.lake/'
research/dossiers/poset-pair-shuffle/PosetPairShuffle.lean
research/dossiers/open-conjecture-results-2026-11-25/AiresKahnDeletion.lean
```

Both hits are unrelated dossiers. `PosetPairShuffle.lean` is a directional bound for sorting probabilities. `AiresKahnDeletion.lean` contains shuffle/score computations. Neither states the chain-plus-induced-2+2 theorem or any of its lemmas.

## 3. sorry / admit / native_decide / axiom — count

```
$ grep -rn -E '\bsorry\b|\badmit\b|native_decide|^\s*axiom\b|\baxiom\s' research/dossiers/poset-disjoint-two-pairs
(no output)                         # grep exit 1 = no match
```

- **Count: 0.** This is vacuous, because there are no Lean files. I grepped every file type in the dossier, not just `.lean`.
- **Build warnings:** none, because there was no build.

## 4. `#print axioms`

**Not applicable.** There is no Lean theorem, so no `#print axioms` was run and there is no output to record.

## 5. Statement fidelity

- **Lean vs. informal:** cannot be assessed, because no Lean statement exists. This is the FAIL above.
- **Informal statement vs. written proof vs. census** — consistent:
  - **Encoding.** The theorem's hypotheses are exactly the profile constraints: 0 ≤ l_q ≤ u_q ≤ n, monotonicity inside each 2-chain, and l_c2 ≤ u_b1, l_b2 ≤ u_c1. I proved the converse (realizability) in `paper.tex` Lemma 2.1. The brute-force check confirmed, for all 29,568 profiles with n ≤ 7, that the encoded relation is a partial order in which Q induces 2+2.
  - **Inclusive bounds.** The "inclusive" 1/3, 2/3 bounds match the checker's `balanced()`, which tests `3a >= e && 3a <= 2e`.
  - **Empty chain.** "A possibly empty" is covered: the all-zero profile is in the universe and is asserted in `main()`.
  - **Normalization.** Normalization (l_b1 = 0 after swapping B and C, n = max(u_b2, u_c2)) loses no case. I checked that every element of A comparable with all of Q is below all of Q or above all of Q, so ordinal-sum factoring removes exactly a prefix and a suffix of A.
  - **Universe.** The loop nest in README §3 / `census.cpp` is exactly equivalent to the constraint set; the equivalence is shown in `paper.tex` Lemma 4.4. My program generated the universe from the predicate instead of the loops, and got the same 34,051,800 profiles in every shard.
- **No weakening or vacuity found.** The hypothesis "induced" (incomparable after transitive closure) is used correctly. The class is nonempty and nontrivial: with A empty, P = 2+2 and Pr[b1 ≺ c1] = 1/2; |A| is unbounded. No hypothesis makes the claim trivial.
- **Written reduction — line-by-line review notes.** None of these affects correctness.
  1. §2, "if t_q is feasible": read this as "if t_q is a legal gap given the deleted-q extension". The bound 3/(3 + t_q − l_q) is correct, and is trivial otherwise.
  2. §2, "By duality, u_z − t_z ≤ 5": this needs the dual threshold of z to equal n − t_z. That holds because Pr[g_z < t_z] < 1/3 < 2/3 < Pr[g_z ≤ t_z]. It is implicit in the README and spelled out in `paper.tex` Lemma 3.3.
  3. §2, "n ≤ Σ L_q ≤ 68" / "at most 72 elements": valid but loose. The normalized universe forces n ≤ 51, and the largest n observed is 51.
  4. §4, "6(69)^4 < 137 million": valid but loose. Widths ≤ 17 give e ≤ 6·18^4 = 629,856, and the largest e observed is 117,612. Every inclusion–exclusion term is below 2·10^6, so int64 is ample.
  5. Typo in §2: "widths17".
  6. `census.cpp` has a stale comment, "Pinned _21 fixture: g_b1[0,101] exceeds table range…". Also, the binary-search variable `f` is assigned inside the loop but that value is never used; it is recomputed after the loop. Both are harmless.
  7. I checked the binary search for completeness. Its invariant gives the least m with 3F(m) ≥ e. A balanced chain pair exists iff that m is balanced, and m = u_q can never test balanced because F(u_q) = e.
- **README "preliminary tests" not re-run.** These are the 10,000 random instances, the 34,461 checks on 547 profiles, and a reviewer's replay of shard 0. Their code is not in the dossier. The full independent recomputation below supersedes them.

## 6. Computational verification performed by this lane

### 6.1 Input hashes (match the README's recorded values)

```
b644c6070b0523bcf552cf92fb347e10a82c752c61fc9a75a4aded8520989b88  census.cpp   (README: same)
17cdc5c57764af5f14666e43e70eb962ee9a15f3288b3b87552d2f1e549d384e  full.log     (README: same)
bab2a358a7b637a54594a60557e194b1fce0fc25e561a10f648ce7b0f821315e  README.md
```

### 6.2 Replay of the dossier census

Run with g++ (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0. The binary went to the session scratchpad instead of `/tmp/coheight4-census`; that is the only deviation from the README command.

```
$ cd research/dossiers/poset-disjoint-two-pairs
$ g++ -O3 -std=c++17 -Wall -Wextra census.cpp -o /tmp/claude-1000/s/028906148363/scratchpad/census/coheight4-census
compile exit=0, stderr 0 bytes (no warnings)
$ /tmp/claude-1000/s/028906148363/scratchpad/census/coheight4-census 0 17 > replay.stdout 2> replay.stderr
exit=0  wall 2.04 s  stderr 0 bytes
$ diff replay.stdout full.log
(no output)                          # diff exit 0 — byte-identical
sha256(replay.stdout) = 17cdc5c57764af5f14666e43e70eb962ee9a15f3288b3b87552d2f1e549d384e
TOTAL 34051800 24485171 9566629 0
```

### 6.3 Independent recomputation (new code, different algorithm)

The source is `indep_census.cpp`, SHA-256 `019fd0073d9656e70c95d64159292f1f8b04a11b33b7f6e4c1335724bcbcaa82`, reproduced verbatim in Appendix A. It was written for this lane without reusing `census.cpp` code.

- **Universe:** generated by filtering generous coordinate boxes through an explicit validity predicate: poset conditions, induced 2+2, widths ≤ 17, and l_b1 = 0. The README loop nest is not used.
- **Counts:** a forward/backward lattice-path DP over states (i, S). Here i ∈ [0, n] is the number of chain elements placed and S is one of the 9 downsets of 2+2. The DP gives e(P), every cross numerator, and the full distribution of every gap g_q. It asserts F[n][Q] = B[0][∅] and Σ_i M_q[i] = e, and checks that the comparable-pair counts are 0 or e.
- **Classification:** same semantics as the dossier (1 = some {b_i, c_j} balanced; else 2 = some {q, a_j} balanced; else 0 = unresolved).
- **Side check:** the README §4 inclusion–exclusion formula, re-implemented from its text, is compared with the DP on e(P) and all four cross numerators for **every** profile.

```
$ g++ -O2 -std=c++17 -Wall -Wextra indep_census.cpp -o indep_census     # exit 0, no warnings
$ ./indep_census 0 17 > indep.stdout 2> indep.stderr                     # exit 0, wall 112.9 s, stderr 0 bytes
TOTAL 34051800 24485171 9566629 0 ie_mismatch 0 maxN 51 maxE 117612
$ diff <(sed -E 's/ ie_mismatch [0-9]+$//' indep.stdout | grep '^shard') <(grep '^shard' full.log)
(no output)                          # all 18 shard rows identical
sha256(indep.stdout) = d6398466985e7a3c2334da73a529c40cac26b5fcba7c9aff35ee31f38b2395e4
```

### 6.4 Brute-force small-case check (third method)

The source is `bruteforce_small.py`, SHA-256 `e00df52fc235348cfb96d1f5451c1c096b309a913b559e341c1f26a808844a88`, reproduced verbatim in Appendix B. It was run with Python 3.12.3 using `python3 -I`.

For each normalized profile with n ≤ NMAX, the script:

1. builds the relation of Lemma 2.1;
2. asserts that the relation is a strict partial order and that every b_i is incomparable with every c_j;
3. enumerates **all** linear extensions by backtracking;
4. asserts that e(P), all four cross numerators, and every chain numerator #{q ≺ a_j} (via the clipped upper endpoint) equal the README inclusion–exclusion values.

| NMAX | profiles | cross-balanced | chain-balanced only | unresolved | exit | wall |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 524 | 499 | 25 | 0 | 0 | 2.3 s |
| 5 | 5,256 | 4,797 | 459 | 0 | 0 | 5.3 s |
| 6 | 13,152 | 11,846 | 1,306 | 0 | 0 | 14.3 s |
| 7 | 29,568 | 26,353 | 3,215 | 0 | 0 | 44.2 s |

## 7. Paper PDF

**TeX engine on this machine.** `pdflatex`, `xelatex`, `lualatex`, `latexmk` and `tectonic` are not on PATH. Research found an existing **Tectonic 0.17.0** binary at `/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic`. Its offline bundle cache is at `~/.cache/tectonic` (bundle v33, LaTeX format already cached). This is the route earlier lanes on nibbles used for the `preprints/c05x` papers (producer `xdvipdfmx (0.1)`). I ran it with `--only-cached --untrusted`: no network access, nothing installed.

**Build** (from the dossier directory):

```
$ SOURCE_DATE_EPOCH=1796774400 /home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic --only-cached --untrusted paper.tex
exit=0
note: using only cached resource files
note: Running TeX ... / Rerunning TeX because "paper.aux" changed ... / Running xdvipdfmx ...
note: Writing `paper.pdf` (108.5029296875 KiB)
```

- **Diagnostic build.** A separate build with `--keep-logs` (log kept in the scratchpad) reported 0 TeX warnings, 0 overfull/underfull boxes, 0 LaTeX warnings, and no undefined references or citations.
- **Reproducibility.** `SOURCE_DATE_EPOCH=1796774400` is 2026-12-09 00:00:00 UTC. With it, repeated builds are byte-identical: verified with two scratch builds, plus the final build equal to the diagnostic build. Rebuilding with the command above should reproduce the SHA-256 below.
- **Rendering.** The pages were rendered with `pdftoppm` and visually inspected, and `pdftotext` extracts the text.

| File | Pages | Size (bytes) | SHA-256 |
|---|---:|---:|---|
| `research/dossiers/poset-disjoint-two-pairs/paper.pdf` | 9 (letter) | 111,107 | `eeea3d1d6892c3ffb34b29162be3a3fbedd22e4093b66103bdd948dff5e10eb8` |
| `research/dossiers/poset-disjoint-two-pairs/paper.tex` | — | 30,771 | `15c17233b4d9704c96a42ca4990b7bb0f623fcee868a8790356cf8c35efbe7e7` |

**Paper contents:**

- **Front matter:** title "Balanced Pairs for a Chain plus an Induced 2+2: a Restricted Case of the 1/3–2/3 Conjecture — Computer-assisted draft preprint, not formally verified"; author "Derek Blair".
- **Abstract:** states the exact restricted scope, says the proof is computer-assisted, and says there is no Lean verification.
- **Theorem 1.1:** carries an explicit scope paragraph.
- **Proof (§2–§5):** follows README §1–§4 with the same constants (5, 8, 17, W = 17) and the full shard table.
- **§6 Verification status:** Lean "There is none" (nothing built, no axioms), then the replay, the independent recomputation, the brute force, and the trust base.
- **References (10).** The four arXiv/aiXiv IDs cited in the README were checked against their abstract pages on 2026-12-09, and titles and authors were corrected to match:
  - arXiv:1811.01500 is Sah, *Improving the 1/3–2/3 conjecture for width two posets*, Combinatorica 41 (2021).
  - arXiv:2510.26134 is Aires–Kahn.
  - arXiv:2609.30888 is Aires–Chan–Pak–Panova.
  - aiXiv:2612.00670 is Malek, an AI-authored aiXiv preprint, and is labelled as such.
- **Omitted reference:** the README's `mathematics.distributed.systems` link is an unverified web claim and was deliberately left out of the paper.

## 8. Resource and policy checks

- **Disk:** 515 GB free on `/` (41% used) at start and at end, well above the 100 GB floor.
- **Nothing installed:** no packages, toolchains or TeX bundles were downloaded (Tectonic was run with `--only-cached`).
- **Repository untouched otherwise:** no branch switch, commit, push, PR action or comment. The only network use was read-only: `gh pr view 346` and fetching four public abstract pages.
- **Scratch artifacts (ephemeral, not in the repo):** everything is under `/tmp/claude-1000/s/028906148363/scratchpad/`:
  - `census/` — replay binary and logs;
  - `indep/` — independent checker, brute-force script and logs;
  - `tex/` — diagnostic build and log, page renders.

## 9. Files changed (all uncommitted, left for the orchestrator)

| Path | Status |
|---|---|
| `research/dossiers/poset-disjoint-two-pairs/paper.tex` | new |
| `research/dossiers/poset-disjoint-two-pairs/paper.pdf` | new |
| `research/dossiers/poset-disjoint-two-pairs/VERIFY-346.md` | new (this file) |

- **No existing file was modified.** `README.md`, `census.cpp` and `full.log` are unchanged; their hashes are in §6.1.
- **Pre-existing untracked files:** `BRIEF.md` and `launch-claude-lane.sh` at the worktree root were already untracked before this lane started, and were not touched.

---

## Appendix A — `indep_census.cpp` (verbatim, SHA-256 019fd007…caa82)

```cpp
// Independent replay of the PR #346 census (verification lane math-verify-346).
// Method differs from the dossier's census.cpp: every count comes from a
// forward/backward lattice-path DP over states (i, S), where i = number of chain
// elements a_1..a_i already placed and S = downset of Q = {b1<b2, c1<c2} placed.
// The universe is generated from the constraint list (generous loop boxes plus an
// explicit validity predicate), not from the dossier's loop nest.
// As a side check, the dossier's inclusion-exclusion count formula is re-implemented
// from the README text and compared with the DP for e(P) and all four cross numerators.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
typedef long long ll;
static const int W = 17;
// Q indices: 0=b1, 1=b2, 2=c1, 3=c2.  below[q] = mask of Q-elements below q.
static const int below[4] = {0, 1, 0, 4};
// The 9 downsets of 2+2 in nondecreasing popcount order (topological for the DP).
static const int masks[9] = {0, 1, 4, 3, 5, 12, 7, 13, 15};

static ll Ftab[64][16], Btab[64][16];

// Poset-validity + normalization predicate (the specification of the universe).
static bool valid(const int l[4], const int u[4]) {
  for (int q = 0; q < 4; q++) if (l[q] < 0 || l[q] > u[q] || u[q] - l[q] > W) return false;
  if (l[0] > l[1] || u[0] > u[1] || l[2] > l[3] || u[2] > u[3]) return false;  // transitivity in each pair
  if (l[3] > u[0] || l[1] > u[2]) return false;  // no forced b/c comparability through the chain
  if (l[0] != 0) return false;                     // normalization (after b<->c swap)
  return true;
}

// Inclusion-exclusion count of weakly increasing gap vectors for one Q-order
// (re-implemented from README section 4).
static ll binom(ll n, int k) {
  if (n < k || n < 0) return 0;
  ll r = 1;
  for (int i = 0; i < k; i++) r = r * (n - i) / (i + 1);
  return r;
}
static ll ie_order(const int l0[4], const int u0[4], const int p[4]) {
  int l[4], u[4];
  for (int i = 0; i < 4; i++) { l[i] = l0[p[i]]; u[i] = u0[p[i]]; }
  for (int i = 1; i < 4; i++) l[i] = std::max(l[i], l[i - 1]);
  for (int i = 2; i >= 0; i--) u[i] = std::min(u[i], u[i + 1]);
  for (int i = 0; i < 4; i++) if (l[i] > u[i]) return 0;
  // sum over the 8 compositions of {1,2,3,4} into consecutive blocks
  ll total = 0;
  for (int cut = 0; cut < 8; cut++) {  // bit k set => block boundary after position k (k=0,1,2)
    ll prod = 1; int start = 0, blocks = 0;
    for (int k = 0; k < 4; k++) {
      bool end = (k == 3) || ((cut >> k) & 1);
      if (end) { prod *= binom((ll)u[start] - l[k] + 1, k - start + 1); start = k + 1; blocks++; }
    }
    total += ((4 - blocks) % 2 ? -prod : prod);
  }
  return total;
}
static const int orders[6][4] = {{0,1,2,3},{0,2,1,3},{0,2,3,1},{2,0,1,3},{2,0,3,1},{2,3,0,1}};

int main(int argc, char** argv) {
  int s0 = argc > 1 ? atoi(argv[1]) : 0, s1 = argc > 2 ? atoi(argv[2]) : W;
  ll T = 0, C1 = 0, C2 = 0, C0 = 0, IEbad = 0, maxE = 0; int maxN = 0;
  for (int ub1 = s0; ub1 <= s1; ub1++) {
    ll t = 0, c1 = 0, c2 = 0, c0 = 0, iebad = 0;
    // Generous boxes containing every value valid() admits (given l_b1 = 0, widths <= W):
    // l_b2 <= u_c1 <= l_c1+W <= l_c2+W <= u_b1+W <= 2W; u_b2 <= l_b2+W <= 3W;
    // l_c1 <= l_c2 <= u_b1 <= W; u_c1 <= l_c1+W <= 2W; u_c2 <= l_c2+W <= 2W.
    // Each 'continue' below skips only tuples that fail a conjunct of valid().
    for (int lb2 = 0; lb2 <= 2 * W; lb2++)
    for (int ub2 = 0; ub2 <= 3 * W; ub2++) {
     if (!(lb2 <= ub2 && ub1 <= ub2 && ub2 - lb2 <= W)) continue;
     for (int lc1 = 0; lc1 <= W; lc1++)
     for (int lc2 = 0; lc2 <= W; lc2++) {
      if (!(lc1 <= lc2 && lc2 <= ub1)) continue;
      for (int uc1 = 0; uc1 <= 2 * W; uc1++) {
       if (!(lc1 <= uc1 && uc1 - lc1 <= W && lb2 <= uc1)) continue;
       for (int uc2 = 0; uc2 <= 2 * W; uc2++) {
      int l[4] = {0, lb2, lc1, lc2}, u[4] = {ub1, ub2, uc1, uc2};
      if (!valid(l, u)) continue;
      int n = std::max(ub2, uc2);
      if (n > maxN) maxN = n;
      // ---- forward DP
      for (int i = 0; i <= n; i++) for (int S = 0; S < 16; S++) { Ftab[i][S] = 0; Btab[i][S] = 0; }
      Ftab[0][0] = 1;
      for (int i = 0; i <= n; i++)
        for (int k = 0; k < 9; k++) {
          int S = masks[k]; ll f = Ftab[i][S]; if (!f) continue;
          if (i < n) { bool ok = true; for (int q = 0; q < 4; q++) if (!((S >> q) & 1) && u[q] <= i) ok = false; if (ok) Ftab[i + 1][S] += f; }
          for (int q = 0; q < 4; q++) {
            if ((S >> q) & 1) continue;
            if ((below[q] & S) != below[q]) continue;
            if (l[q] > i || i > u[q]) continue;
            Ftab[i][S | (1 << q)] += f;
          }
        }
      // ---- backward DP
      for (int i = n; i >= 0; i--)
        for (int k = 8; k >= 0; k--) {
          int S = masks[k];
          if (i == n && S == 15) { Btab[i][S] = 1; continue; }
          ll b = 0;
          if (i < n) { bool ok = true; for (int q = 0; q < 4; q++) if (!((S >> q) & 1) && u[q] <= i) ok = false; if (ok) b += Btab[i + 1][S]; }
          for (int q = 0; q < 4; q++) {
            if ((S >> q) & 1) continue;
            if ((below[q] & S) != below[q]) continue;
            if (l[q] > i || i > u[q]) continue;
            b += Btab[i][S | (1 << q)];
          }
          Btab[i][S] = b;
        }
      ll e = Ftab[n][15];
      if (e <= 0 || e != Btab[0][0]) { fprintf(stderr, "DP inconsistency\n"); return 3; }
      if (e > maxE) maxE = e;
      // ---- cross numerators N[x][y] = #{x before y}, and gap marginals M[q][i] = #{g_q = i}
      ll N[4][4] = {}; static ll M[4][64];
      for (int q = 0; q < 4; q++) for (int i = 0; i <= n; i++) M[q][i] = 0;
      for (int i = 0; i <= n; i++)
        for (int k = 0; k < 9; k++) {
          int S = masks[k]; ll f = Ftab[i][S]; if (!f) continue;
          for (int q = 0; q < 4; q++) {
            if ((S >> q) & 1) continue;
            if ((below[q] & S) != below[q]) continue;
            if (l[q] > i || i > u[q]) continue;
            ll through = f * Btab[i][S | (1 << q)];
            M[q][i] += through;
            for (int y = 0; y < 4; y++) if (y != q && !((S >> y) & 1)) N[q][y] += through;
          }
        }
      for (int q = 0; q < 4; q++) { ll s = 0; for (int i = 0; i <= n; i++) s += M[q][i]; if (s != e) { fprintf(stderr, "marginal mismatch\n"); return 3; } }
      // ---- side check: README inclusion-exclusion vs DP
      {
        ll eie = 0, Nie[4][4] = {};
        for (int o = 0; o < 6; o++) {
          ll z = ie_order(l, u, orders[o]); eie += z;
          for (int a = 0; a < 4; a++) for (int b = a + 1; b < 4; b++) Nie[orders[o][a]][orders[o][b]] += z;
        }
        bool bad = (eie != e);
        for (int x = 0; x < 2; x++) for (int y = 2; y < 4; y++) if (Nie[x][y] != N[x][y]) bad = true;
        if (bad) iebad++;
      }
      // ---- classify: 1 = some cross pair balanced; 2 = else some chain/outsider pair; 0 = none
      auto bal = [&](ll x) { return 3 * x >= e && 3 * x <= 2 * e; };
      int cls = 0;
      for (int x = 0; x < 2 && !cls; x++) for (int y = 2; y < 4 && !cls; y++) if (bal(N[x][y])) cls = 1;
      if (!cls)
        for (int q = 0; q < 4 && !cls; q++) {
          ll cum = 0;  // after adding M[q][j-1]: #{q before a_j} = #{g_q <= j-1}
          for (int j = 1; j <= n; j++) {
            cum += M[q][j - 1];
            if (j <= l[q] && cum != 0) { fprintf(stderr, "comparable-below violated\n"); return 3; }
            if (j > u[q] && cum != e) { fprintf(stderr, "comparable-above violated\n"); return 3; }
            if (j > l[q] && j <= u[q] && bal(cum)) { cls = 2; break; }
          }
        }
      t++; if (cls == 1) c1++; else if (cls == 2) c2++; else {
        c0++; fprintf(stderr, "UNRESOLVED l=%d,%d,%d,%d u=%d,%d,%d,%d e=%lld\n", l[0], l[1], l[2], l[3], u[0], u[1], u[2], u[3], e);
      }
       }  // uc2
      }   // uc1
     }    // lc1, lc2
    }     // lb2, ub2
    printf("shard %d profiles %lld outsider %lld chain %lld unresolved %lld ie_mismatch %lld\n", ub1, t, c1, c2, c0, iebad);
    fflush(stdout);
    T += t; C1 += c1; C2 += c2; C0 += c0; IEbad += iebad;
  }
  printf("TOTAL %lld %lld %lld %lld ie_mismatch %lld maxN %d maxE %lld\n", T, C1, C2, C0, IEbad, maxN, maxE);
  return (C0 || IEbad) ? 2 : 0;
}
```

## Appendix B — `bruteforce_small.py` (verbatim, SHA-256 e00df52f…44a88)

Run as `python3 -I bruteforce_small.py NMAX` for NMAX in {3, 5, 6, 7}.

```python
"""Brute-force sanity check for small normalized profiles (verification lane math-verify-346).

For every normalized profile with n = max(u_b2, u_c2) <= NMAX, build the poset from the
profile (Lemma 2.1 converse), confirm it is a strict partial order in which Q induces 2+2,
enumerate ALL linear extensions by backtracking, and compare:
  * e(P) and every pair numerator against the README inclusion-exclusion formula
    (cross pairs: sum over Q-orders; chain pairs: clipped upper endpoint);
  * the census classification (1 = balanced cross pair, 2 = else balanced chain pair, 0 = none).
"""
import sys
from math import comb

W, NMAX = 17, int(sys.argv[1]) if len(sys.argv) > 1 else 4
ORD = [(0, 1, 2, 3), (0, 2, 1, 3), (0, 2, 3, 1), (2, 0, 1, 3), (2, 0, 3, 1), (2, 3, 0, 1)]


def C(n, k):
    return comb(n, k) if n >= k >= 0 else 0


def ie_order(L, U, p):
    l = [L[i] for i in p]; u = [U[i] for i in p]
    for i in range(1, 4): l[i] = max(l[i], l[i - 1])
    for i in range(2, -1, -1): u[i] = min(u[i], u[i + 1])
    if any(l[i] > u[i] for i in range(4)): return 0
    tot = 0
    for cut in range(8):
        prod, start, blocks = 1, 0, 0
        for k in range(4):
            if k == 3 or (cut >> k) & 1:
                prod *= C(u[start] - l[k] + 1, k - start + 1); start = k + 1; blocks += 1
        tot += -prod if (4 - blocks) % 2 else prod
    return tot


def ie_count(L, U):
    return sum(ie_order(L, U, p) for p in ORD)


def profiles():
    for ub in range(W + 1):
        for lc in range(ub + 1):
            for ld in range(lc, ub + 1):
                for uc in range(lc, lc + W + 1):
                    for lb in range(uc + 1):
                        for u2 in range(max(lb, ub), lb + W + 1):
                            for u4 in range(max(ld, uc), ld + W + 1):
                                if max(u2, u4) <= NMAX:
                                    yield [0, lb, lc, ld], [ub, u2, uc, u4]


def check(L, U):
    n = max(U[1], U[3]); N = 4 + n  # elements 0..3 = b1,b2,c1,c2; 4+i-1 = a_i
    less = [[False] * N for _ in range(N)]
    less[0][1] = less[2][3] = True
    for i in range(1, n + 1):
        for j in range(i + 1, n + 1): less[3 + i][3 + j] = True
        for q in range(4):
            if i <= L[q]: less[3 + i][q] = True
            if i > U[q]: less[q][3 + i] = True
    for x in range(N):  # strict partial order: irreflexive + transitive as given
        assert not less[x][x]
        for y in range(N):
            if less[x][y]:
                assert not less[y][x]
                for z in range(N):
                    if less[y][z]: assert less[x][z], (L, U, x, y, z)
    for bi in (0, 1):
        for cj in (2, 3): assert not less[bi][cj] and not less[cj][bi]
    preds = [sum(1 << x for x in range(N) if less[x][y]) for y in range(N)]
    before = [[0] * N for _ in range(N)]; e = 0; order = []

    def rec(placed):
        nonlocal e
        if placed == (1 << N) - 1:
            e += 1
            for a in range(N):
                for b in range(a + 1, N): before[order[a]][order[b]] += 1
            return
        for y in range(N):
            if not (placed >> y) & 1 and (preds[y] & placed) == preds[y]:
                order.append(y); rec(placed | (1 << y)); order.pop()
    rec(0)
    assert e == ie_count(L, U), ("e", L, U)
    for bi in (0, 1):
        for cj in (2, 3):
            assert before[bi][cj] == sum(ie_order(L, U, p) for p in ORD if p.index(bi) < p.index(cj))
    for q in range(4):
        for j in range(L[q] + 1, U[q] + 1):
            V = list(U); V[q] = j - 1
            assert before[q][3 + j] == ie_count(L, V), ("clip", L, U, q, j)
    bal = lambda x: e <= 3 * x <= 2 * e
    if any(bal(before[bi][cj]) for bi in (0, 1) for cj in (2, 3)): return 1
    if any(bal(before[q][3 + j]) for q in range(4) for j in range(L[q] + 1, U[q] + 1)): return 2
    return 0


cnt = [0, 0, 0]; tot = 0
for L, U in profiles():
    cnt[check(L, U)] += 1; tot += 1
print(f"NMAX {NMAX} profiles {tot} cross {cnt[1]} chain {cnt[2]} unresolved {cnt[0]}")
sys.exit(1 if cnt[0] else 0)
```
