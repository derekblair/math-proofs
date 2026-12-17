Neon brainstorm/review (HP); not a proof; native review pending

# Adversarial Claim Review: $m_2(7, 3) \ge 256$ (`pg73_256.txt`)

## Executive Verdict

- **Mathematical correctness of `pg73_256.txt`:** **PASS (100% verified independently).** The file defines a genuine, **complete** $256$-cap in $\mathrm{PG}(7, 3)$ spanning all $8$ dimensions (dual ternary code $[256, 248, 4]_3$; cap-code $[256, 8, 156]_3$).
- **Novelty / Claim status:** **REJECT AS A NEW DISCOVERY (TRIVIAL COROLLARY OF FUNSEARCH 2023/2024).**
  Do **not** claim this as a new record. `pg73_256.txt` is **linearly equivalent** (with zero translation shift) to the projective quotient $K_{\mathrm{FS}}/\{\pm 1\}$ of the **already-published FunSearch $512$-cap** (Romera-Paredes et al., *Nature* 625, Dec 2023 / Jan 2024, Fig. 4c & Supplement E.23), whose published membership predicate is **manifestly centrally symmetric ($-K_{\mathrm{FS}} = K_{\mathrm{FS}}$) and avoids $0$**. Comparing against Edel's $248$ compares against a **2012** survey written 11 years before FunSearch broke $496 = 2\cdot 248 \to 512$. At most, this is a **table-update footnote crediting FunSearch (2023/2024)** — *if* live tables (`yvesedel.de`, `codetables.de`) haven't already logged it.

---

## 1. Independent Verification of `pg73_256.txt` (Task 1)

I wrote a completely independent Python verification script (reusing no code from `check_proj_cap.py` or `hp_cap.py`) and verified `/workspace/research/HIGHPROFILE/capset/pg73/pg73_256.txt` in two distinct ways:

1. **Input integrity:** Exactly $256$ lines (all non-empty), every line length $8$, every character strictly in `{'0','1','2'}`, zero vector `(0,0,0,0,0,0,0,0)` absent.
2. **Projective distinctness:** Formed the full double cover $D = S \cup (-S) \subset \mathbb{F}_3^8$; confirmed $|D| = 512 = 2 \times 256$, proving all $256$ lines $\langle v_i \rangle$ are pairwise distinct ($\mathrm{rank}_{\mathbb{F}_3}\{v_i, v_j\} = 2$ for all $i < j$).
3. **Collinearity check — Method A (explicit all-pairs line enumeration):** For all $\binom{256}{2} = 32{,}640$ pairs $(v_i, v_j)$, computed both non-endpoint points $v_i + v_j$ and $v_i - v_j \pmod 3$ on the projective line $\langle v_i, v_j \rangle$ and tested membership in $D = S \cup (-S)$. Result: **`bad_hits = 0`**.
4. **Collinearity check — Method B (coding-theoretic parity-check matrix $H \in \mathbb{F}_3^{8 \times 256}$):**
   - Exact Gaussian elimination over $\mathbb{F}_3$: **`rank(H) = 8`** (full span in $\mathrm{PG}(7,3)$).
   - Checked all triples for $a v_i + b v_j + c v_k = 0$ ($a,b,c \in \{1,2\}$) via base-$3$ key lookup in $D$: **`dep3 = 0`**, certifying that the dual code $C^\perp$ has parameters **$[256, 248, \ge 4]_3$** (hence $d^\perp = 4$, since $256 > m_2(6,3)$ / by sphere-packing $d^\perp \le 4$? Specifically $1 + 2\cdot 256 + 4\binom{256}{2} > 3^8$, so $d^\perp = 4$ exactly!).
5. **Exact cap-code $C(K)$ weight enumerator** (all $3^8 = 6561$ codewords):
   - $C(K)$ is a projective **$[256, 8, 156]_3$** linear code (note Griesmer lower bound for $d=156, k=8$ is $237 \le 256$, so $C(K)$ itself is not distance-optimal; only its dual $[256, 248, 4]_3$ matches the cap record).
   - Projective hyperplane intersection distribution ($256 - \text{wt}$): max $100$ ($16$ hyperplanes), min $48$ ($8$ hyperplanes).
6. **Completeness check in $\mathrm{PG}(7, 3)$:** Enumerated all projective points covered by secants of the $256$ points across all $32{,}640$ pairs:
   - $256$ cap points $+ 3024$ covered external points $+ \mathbf{0}$ uncovered points $= 3280 = (3^8 - 1)/2$.
   - Verdict: The $256$-cap is **complete** in $\mathrm{PG}(7, 3)$ (`256^c`); no $257$th point can be added without modifying existing points.

### Adversarial Audit of `capset/pg73/check_proj_cap.py`
The script's core projective check is **correct on valid `{0,1,2}` input** (for $x \in \{1,2\}$, $x^2 \equiv 1 \pmod 3$, so multiplying by the first nonzero digit canonizes $\pm v$). Two minor defensive bugs to fix if reused on untrusted inputs:
- **Bug 1 (digit validation missing):** `int(c)` accepts digits `'3'`..`'9'`. A corrupted input containing `'3'` has `if x:` evaluate `True` while `(3*y)%3 == 0` silently collapses the vector to `(0,...,0)`! Fix: assert `set(l.strip()) <= {'0','1','2'}`.
- **Bug 2 (integer-division display):** `bad // 3 if bad else 0` silently prints `0` if `bad` were `1` or `2` (impossible for valid collinear triples since each collinear triple hits `6` ordered/signed checks — actually wait: for a single collinear triple $\{u, v, w\}$, each of the 3 pairs $(u,v), (u,w), (v,w)$ hits ONE of $s \in \{1,2\}$, giving `bad = 3`, so `bad % 3 == 0` always; still better to `assert bad % 3 == 0`).

---

## 2. Adversarial Novelty & Literature Audit (Task 2)

### 2.1. Edel's Table Definition (`refs/capsurvey.txt`)
In Bierbrauer & Edel, *Large caps in projective Galois spaces* (2012, `refs/capsurvey.txt`):
- Section 1 (p. 1): $m_2(r, q)$ is **explicitly** the maximum size of a cap in $\mathrm{PG}(r, q)$ — the exact same object.
- Section 8, Table 1 (p. 8): Entry $(d=7, q=3)$ is **`248^c`**, where superscript `c` merely records that the cap is complete (citing Edel & Bierbrauer, *Large caps in small spaces*, DCC 23, 2001, 197–212).
- **Critical date check:** `capsurvey.txt` is from **2012**! Before FunSearch (Dec 2023), $248$ in $\mathrm{PG}(7,3)$ WAS the record (and its doubling $2 \times 248 = 496$ was the standing record for $r_3(\mathbb{F}_3^8)$ until FunSearch reached $512$).

### 2.2. Proof That `256` Is Already Implicitly Contained in FunSearch (2023/2024)
The **adversarial kill shot** comes directly from checking `refs/capset-constructions/code/verify_funsearch.py` (which implements the exact published membership predicate from Romera-Paredes et al., *Nature* 625 (2024), Fig. 4c & Supplement E.23):

1. **Published FunSearch $512$-cap is ALREADY centrally symmetric and avoids $0$ — on the nose, with zero modification!**
   In the published predicate `predicate_part(x)`:
   - Every selected vector has Hamming weight $4$, $5$, or $8$ $\implies 0 \notin K_{\mathrm{FS}}$.
   - Every membership test uses only `support(x)`, `zeros(x)`, `rho = sum(x[i] == x[8-i])`, and `x[i]*x[8-i] % 3 != 1` — all manifestly invariant under $x \mapsto -x \pmod 3$.
   - Independent check over all $3^8 = 6561$ vectors confirms:
     - `len(FS) = 512`, `0 in FS = False`, `(-FS == FS) = True`.
2. **Exact linear equivalence (zero translation!):**
   Holden's map `to_funsearch` in `verify_funsearch.py` is **strictly linear** (`to_funsearch(0) == 0`, rank $8$ over $\mathbb{F}_3$). Independent check confirms:
   $$\text{to\_funsearch}\bigl(S \cup (-S)\bigr) \;=\; K_{\mathrm{FS}} \quad \text{(EXACT set equality!)}.$$
   Therefore, `pg73_256.txt` is **projectively equivalent** to $K_{\mathrm{FS}} / \{\pm 1\} \subset \mathrm{PG}(7, 3)$!
3. **The quotient step is a one-line classical converse of doubling:**
   For any affine cap $K \subset \mathbb{F}_3^{d+1} \setminus \{0\}$ with $-K = K$, $\bar{K} = K/\{\pm 1\} \subset \mathrm{PG}(d, 3)$ is automatically a projective cap of size $|K|/2$ (if $\epsilon_1 x + \epsilon_2 y + \epsilon_3 z = 0$ for distinct $[x],[y],[z] \in \bar{K}$, then $\epsilon_i x_i \in K$ are distinct and sum to $0$). This is literally the converse of Mukhopadhyay's 1978 doubling theorem (Theorem 1 of `capsurvey.txt`).

### 2.3. Has $m_2(7, 3) \ge 256$ Already Been Written Down Explicitly (2024–2026)?
- **Before Dec 2023:** **No.** Any $256$-cap in $\mathrm{PG}(7,3)$ doubles to a $512$-cap in $\mathbb{F}_3^8$, whereas $496$ was the world record until FunSearch (Dec 2023).
- **In Holden (`arXiv:2611.19543`, Nov 2026):** Checked locally (`tex/main.tex`) — Holden tabulates only affine $r_3(\mathbb{F}_3^d)$ and does not state $m_2(7,3) \ge 256$.
- **On `arxiv.org/abs` (2023–2026):** Targeted searches for `"PG(7,3)"`, `"m_2(7,3)"`, `"256-cap"`, `"FunSearch" "projective"`, `"[256, 248, 4]"` found no arXiv abstract explicitly stating $m_2(7,3) \ge 256$.
- **Unchecked non-arXiv sources (MUST check before making even a footnote claim!):** Under the network rule we did **not** inspect:
  1. **Romera-Paredes et al., *Nature* 625 (2024), Supplementary Information E.2** (explicitly analyzes the symmetries of the $512$-cap; may already remark that it is a doubled projective $256$-cap!).
  2. **Yves Edel's live cap tables (`yvesedel.de`)** and **Markus Grassl's live Code Tables (`codetables.de`)** for ternary `[256, 248, 4]_3` codes (or `[n, n-8, 4]_3` for $n \ge 256$).
  3. Recent *Designs, Codes and Cryptography* / *Finite Fields Appl.* / *J. Combin. Des.* notes not posted to arXiv.

---

## 3. Final Recommendation

1. **DO NOT claim `$m_2(7, 3) \ge 256$` as a new result or record.** It is mathematically valid, complete, and verified, **but** it is literally $K_{\mathrm{FS}}/\{\pm 1\}$ from FunSearch's Dec 2023 *Nature* paper (already centrally symmetric and avoiding $0$ in its published formula). Presenting it as our own improvement over a 2012 survey would fail basic scholarly scrutiny.
2. **Acceptable uses:**
   - **As a seed/tool:** $\bar{B} \subset \mathrm{PG}(7,3)$ (`256^c`) is already complete, so direct point-addition fails; and in `CAPSET_IDEAS.md` Section 0 we already proved exhaustively that every $\mathrm{PG}(5,3)$ section of $\bar{B}$ has size $\le 48$, so $PR_2(\bar{B}, g) \le 4(256+48) = 1216$ (cannot beat Edel's $1216$ in $\mathrm{PG}(9,3)$).
   - **As a table-hygiene note (crediting FunSearch):** If you later check `codetables.de` / `yvesedel.de` (on a machine with full web access) and find `[256, 248, 4]_3` / `m_2(7,3) = 248` still un-updated, submitting a 2-line erratum **explicitly attributing the $256$-cap to FunSearch (Romera-Paredes et al., 2024)** is clean community hygiene — not a claim of our own.
3. **Real high-profile targets remain:** $\mathrm{PG}(8,3) > 541$ (not implied by Holden's non-centrally-symmetric $1104$-cap!), $\mathrm{PG}(9,3) > 1216$ / $\mathbb{F}_3^{10} > 2432$, $\mathrm{PG}(11,3) > 6464$ / $\mathbb{F}_3^{12} > 12928$, or pivoting to Ramsey DS1 / Hadwiger–Nelson `<509` (see `CRITIQUE_SHORTLIST.md`).
