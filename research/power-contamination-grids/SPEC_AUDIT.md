# Adversarial Specification Audit: Lean Encoding vs. Mehiri–Nadji (arXiv:2509.12756v3)

Files audited:
- `paper.txt` (arXiv:2509.12756v3, *The Power Contamination Problem on Grids Revisited: Optimality, Combinatorics, and Links to Integer Sequences*, Mehiri–Nadji)
- `PowerContamination2xOdd.lean` (Conjecture 2)
- `PowerContaminationOddSquare.lean` (Conjecture 3)

---

## Verdict

**FAITHFUL**

Both Lean files faithfully formalize the power contamination model of Mehiri–Nadji (arXiv:2509.12756v3, §2.1) and prove the exact mathematical statements of **Conjecture 2** (`PC2F.conj2_lower`, `PC2F.conj2_exists`, `PC2F.conj2_count`) and **Conjecture 3** (`PCBox.conj3_lower`, `PCBox.conj3_count`, proved for all $k \ge 0$, strictly covering $k \ge 1$).

Adversarial checks across rules (a)–(h), boundary-truncated Moore/von Neumann neighborhoods in Conditions (i)/(ii), off-grid cell leakage, Algorithm 1 equivalence, coordinate orientation, cardinality minimality, Large Schröder indexing, labeled-subset (`Finset`) counting, and Lean axiom hygiene uncovered **zero mathematical discrepancies or weakenings**. Only minor specification-packaging and hygiene improvements are noted in Items 3, 5, and 6 (most notably: `PowerContaminationOddSquare.lean` omits an explicit `conj3_exists`/`schroeder_pos` lemma—though nonemptiness follows immediately from `schroeder 0 = 1`—and neither file exposes a single `Optimal` predicate or proves the meta-equivalences with Algorithm 1 and Conditions (i)/(ii) inside Lean).

---

## Findings

### 1. Rules (a)–(h) and coordinate indexing

**Result: Exact match.**

The paper uses 1-indexed coordinates $(i, j) \in [n] \times [m]$ (`paper.txt`, lines 126–129):
> `Each cell is identified by its coordinates (i, j), where i ∈ [n] and j ∈ [m] denote the row and column indices, respectively, with [k] = {1, . . . , k} for every integer k ≥ 1. The set of all cells of G(n, m) is Vn,m = {(i, j) | i ∈ [n], j ∈ [m]}.`

The paper lists the eight contamination rules for $u = (i, j) \in V_{n,m}$ (`paper.txt`, lines 153–160):
> `(a) v = (i − 1, j − 1) and w = (i + 1, j + 1);`
> `(b) v = (i + 1, j − 1) and w = (i − 1, j + 1);`
> `(c) v = (i − 1, j) and w = (i + 1, j);`
> `(d) v = (i, j − 1) and w = (i, j + 1);`
> `(e) v = (i, j − 1) and w = (i − 1, j);`
> `(f) v = (i, j − 1) and w = (i + 1, j);`
> `(g) v = (i + 1, j) and w = (i, j + 1);`
> `(h) v = (i − 1, j) and w = (i, j + 1).`

Both Lean files define `Threat` **byte-for-byte identically** (`PowerContamination2xOdd.lean`, `PC2G.Threat`, lines 314–322; `PowerContaminationOddSquare.lean`, `PCBox.Threat`, lines 451–459) using 0-indexed coordinates `(i, j)` with `i < n, j < m` (corresponding to 1-indexed `(i + 1, j + 1)`):
```lean
def Threat (C : ℕ → ℕ → Prop) (i j : ℕ) : Prop :=
  (1 ≤ i ∧ 1 ≤ j ∧ C (i-1) (j-1) ∧ C (i+1) (j+1)) ∨   -- (a)
  (1 ≤ i ∧ 1 ≤ j ∧ C (i+1) (j-1) ∧ C (i-1) (j+1)) ∨   -- (b)
  (1 ≤ i ∧ C (i-1) j ∧ C (i+1) j) ∨                   -- (c)
  (1 ≤ j ∧ C i (j-1) ∧ C i (j+1)) ∨                   -- (d)
  (1 ≤ i ∧ 1 ≤ j ∧ C i (j-1) ∧ C (i-1) j) ∨           -- (e)
  (1 ≤ j ∧ C i (j-1) ∧ C (i+1) j) ∨                   -- (f)
  (C (i+1) j ∧ C i (j+1)) ∨                           -- (g)
  (1 ≤ i ∧ C (i-1) j ∧ C i (j+1))                     -- (h)
```

Rule-by-rule audit under the shift $(I, J) \mapsto (i, j) = (I - 1, J - 1)$:

| Rule | Paper (`paper.txt`) | Lean (`PC2G.Threat` / `PCBox.Threat`) | Lower guards for `ℕ` subtraction | Match? |
| :--- | :--- | :--- | :--- | :--- |
| (a) | Line 153: `(i−1, j−1)` and `(i+1, j+1)` | Line 315 / 452: `1 ≤ i ∧ 1 ≤ j ∧ C (i-1) (j-1) ∧ C (i+1) (j+1)` | `1 ≤ i`, `1 ≤ j` (both `-1` guarded) | Exact |
| (b) | Line 154: `(i+1, j−1)` and `(i−1, j+1)` | Line 316 / 453: `1 ≤ i ∧ 1 ≤ j ∧ C (i+1) (j-1) ∧ C (i-1) (j+1)` | `1 ≤ i`, `1 ≤ j` (both `-1` guarded) | Exact |
| (c) | Line 155: `(i−1, j)` and `(i+1, j)` | Line 317 / 454: `1 ≤ i ∧ C (i-1) j ∧ C (i+1) j` | `1 ≤ i` (`i-1` guarded) | Exact |
| (d) | Line 156: `(i, j−1)` and `(i, j+1)` | Line 318 / 455: `1 ≤ j ∧ C i (j-1) ∧ C i (j+1)` | `1 ≤ j` (`j-1` guarded) | Exact |
| (e) | Line 157: `(i, j−1)` and `(i−1, j)` | Line 319 / 456: `1 ≤ i ∧ 1 ≤ j ∧ C i (j-1) ∧ C (i-1) j` | `1 ≤ i`, `1 ≤ j` (both `-1` guarded) | Exact |
| (f) | Line 158: `(i, j−1)` and `(i+1, j)` | Line 320 / 457: `1 ≤ j ∧ C i (j-1) ∧ C (i+1) j` | `1 ≤ j` (`j-1` guarded) | Exact |
| (g) | Line 159: `(i+1, j)` and `(i, j+1)` | Line 321 / 458: `C (i+1) j ∧ C i (j+1)` | None needed (no `-1`) | Exact |
| (h) | Line 160: `(i−1, j)` and `(i, j+1)` | Line 322 / 459: `1 ≤ i ∧ C (i-1) j ∧ C i (j+1)` | `1 ≤ i` (`i-1` guarded) | Exact |

- Every `i - 1` and `j - 1` in `ℕ` is guarded by `1 ≤ i` and `1 ≤ j` respectively, so truncated subtraction (`0 - 1 = 0`) can never falsely fire at row `0` or column `0`.
- All 8 rules are present, in identical order `(a)`–`(h)`, with none missing, extra, or orientation-swapped (consistent with the paper's own applications of `(e)`, `(f)`, `(g)` in Proposition 1(B), line 343, and Lemma 3, lines 402–405).
- Upper-bound guards (`i + 1 < n`, `j + 1 < m`) are omitted from `Threat`; this is analyzed in Item 3 and shown to be harmless for `Contam`.

---

### 2. Equivalence of Conditions (i)/(ii) and Rules (a)–(h), including boundary cells

**Result: Strictly equivalent at every cell (interior, boundary, and corner) for all $n, m \ge 1$; the paper's definition is internally consistent, and Lean matches both.**

The paper defines the threat conditions in `paper.txt`, lines 132–136 and lines 145–148:
> `A cell u is said to be threatened with contamination by two contaminated cells v and w if at least one of the following conditions holds:`
> `(i) Both v and w belong to the von Neumann neighborhood of u, i.e., v, w ∈ V N (u).`
> `(ii) Both v and w belong to the Moore neighborhood of u, and their Moore neighborhoods intersect only at u, i.e., v, w ∈ M (u) and M (v) ∩ M (w) = {u}.`
> ...
> `Figure 1: Moore and von Neumann neighborhoods of an interior cell, a corner cell, and a boundary cell. The reference cell is shown in orange, and its neighborhood cells are shown in red.`
> `Therefore, a cell u = (i, j) ∈ Vn,m is contaminated by two contaminated cells v and w if and only if at least one of the rules (a)–(h) is satisfied.`

Figure 1 indicates open neighborhoods truncated to $V_{n,m}$, and Algorithm 1 (`paper.txt`, line 191) tests $u \in V_{n,m} \setminus C(S)$ against two distinct cells $v, w \in C(S)$, so $u, v, w$ are pairwise distinct.

**Claim.** For *every* grid $G(n, m)$ ($n, m \ge 1$), *every* cell $u = (i, j) \in V_{n,m}$, and *every* pair of distinct cells $v, w \in V_{n,m} \setminus \{u\}$, the disjunction `(i) ∨ (ii)` is **identical** to rules `(a)`–`(h)` (restricted to in-grid $v, w$). This holds under **all four** readings of $M(\cdot)$ (open or closed, truncated to $V_{n,m}$ or untruncated in $\mathbb{Z}^2$).

**Proof.**
1. **Condition (i) $\iff$ rules (c)–(h):** The six unordered pairs of distinct elements of $VN(u) = \{(i-1,j),(i+1,j),(i,j-1),(i,j+1)\} \cap V_{n,m}$ are literally the in-grid instances of rules (c)–(h).
2. **Rules (a)–(b) $\implies$ Condition (ii):** For $\{v, w\} = \{(i-1,j-1),(i+1,j+1)\}$ or $\{(i+1,j-1),(i-1,j+1)\}$ with $v, w \in V_{n,m}$, we have $v, w \in M(u)$, and already in $\mathbb{Z}^2$ the closed Moore neighborhoods intersect only at $\{u\}$. Intersecting with $V_{n,m}$ (which contains $u$) and optionally removing $\{v, w\}$ (neither equals $u$) still yields $\{u\}$.
3. **No spurious Condition (ii) pair at any cell (including boundaries/corners):** Suppose $v, w \in M(u) \setminus \{u\}$ are distinct, not both in $VN(u)$, and not diagonally opposite corners of $u$. Then at least one is a diagonal neighbor of $u$; write $v = (i + s_1, j + s_2)$ with $s_1, s_2 \in \{-1, 1\}$ (so $i, i + s_1 \in [n]$ and $j, j + s_2 \in [m]$). Write $w = (i + t_1, j + t_2)$ with $t_1, t_2 \in \{-1, 0, 1\}$, $(t_1, t_2) \notin \{(0,0), (s_1, s_2), (-s_1, -s_2)\}$. Since $(t_1, t_2) \ne (-s_1, -s_2)$, either $t_1 \in \{0, s_1\}$ or $t_2 \in \{0, s_2\}$.
   - If $t_1 \in \{0, s_1\}$ and $w \ne (i + s_1, j)$: take $x = (i + s_1, j)$. Because $V_{n,m} = [n] \times [m]$ is a **Cartesian product**, $i + s_1 \in [n]$ (from $v$) and $j \in [m]$ (from $u$) guarantee $x \in V_{n,m}$—truncation at the grid boundary can never exclude $x$. Clearly $x \notin \{u, v, w\}$, $\|x - v\|_\infty = \max(0, |-s_2|) = 1$, and $\|x - w\|_\infty = \max(|s_1 - t_1|, |-t_2|) = 1$. Thus $x \in (M_{\mathrm{open}}(v) \cap M_{\mathrm{open}}(w)) \setminus \{u\}$.
   - If $w = (i + s_1, j)$: take $x' = (i, j + s_2) \in V_{n,m} \setminus \{u, v, w\}$ (in-grid since $i \in [n]$ from $u$ and $j + s_2 \in [m]$ from $v$). Then $\|x' - v\|_\infty = 1$ and $\|x' - w\|_\infty = 1$, so $x' \in (M_{\mathrm{open}}(v) \cap M_{\mathrm{open}}(w)) \setminus \{u\}$.
   - The case $t_2 \in \{0, s_2\}$ is symmetric (using $(i, j + s_2)$ unless $w = (i, j + s_2)$, in which case $(i + s_1, j)$ works).

   In every case $|M(v) \cap M(w)| \ge 2$ (for both open and closed, truncated and untruncated $M$), so Condition (ii) fails. $\square$

(Also independently verified exhaustively by script for all $1 \le n, m \le 6$ across all four neighborhood variants: 0 mismatches.)

*Minor paper-text observations (not Lean issues):*
- The symbolic clauses in `paper.txt` lines 134–136 omit an explicit $v \ne w$, relying on the English "two contaminated cells $v$ and $w$" (lines 132, 147, 310) and Figure 2's explicit rules (a)–(h); if $v = w$ were permitted, every cell adjacent to a single seed would satisfy (i).
- In `paper.txt` line 182 ("A corner cell can be contaminated by exactly one rule"), $n, m \ge 2$ is tacitly assumed (when $n = 1$ or $m = 1$, corner cells cannot be contaminated by any rule).
- In `paper.txt` line 353 (proof of Proposition 1(C)), the paper omits rule (e) from the first list ("rules (a), (b), (c), and (h) cannot apply") while still omitting it from the remaining list ("The remaining applicable rules are (d), (f), and (g)").
- Lean directly formalizes the operative rules (a)–(h), which coincide identically with Conditions (i)/(ii).

---

### 3. Off-grid cells and upper-bound guards

**Result: Sound — no off-grid cell can ever belong to `Contam S`, and omitting upper-bound guards (`i + 1 < n`, `j + 1 < m`) in `Threat` provably does not change `Contam S` or `Contaminating S`.**

In both `PowerContamination2xOdd.lean` (`PC2G`, lines 325–336) and `PowerContaminationOddSquare.lean` (`PCBox`, lines 462–473):
```lean
def Closed (n m : ℕ) (C : ℕ → ℕ → Prop) : Prop :=
  ∀ i j, i < n → j < m → Threat C i j → C i j

def InS {n m : ℕ} (S : Finset (Fin n × Fin m)) (i j : ℕ) : Prop :=
  ∃ (hi : i < n) (hj : j < m), ((⟨i, hi⟩ : Fin n), (⟨j, hj⟩ : Fin m)) ∈ S

def Contam {n m : ℕ} (S : Finset (Fin n × Fin m)) (i j : ℕ) : Prop :=
  ∀ C : ℕ → ℕ → Prop, (∀ a b, InS S a b → C a b) → Closed n m C → C i j

def Contaminating {n m : ℕ} (S : Finset (Fin n × Fin m)) : Prop :=
  ∀ p : Fin n × Fin m, Contam S p.1 p.2
```

Notice that `Threat C i j` queries `C (i+1) _` and `C _ (j+1)` without requiring `i + 1 < n` or `j + 1 < m` (so at row `i = n - 1` or column `j = m - 1`, `Threat` inspects `C` at row `n` or column `m`, outside the grid). We check two questions:

1. **Can an off-grid cell ever lie in `Contam S`?**
   **No.** Define $C_0(a, b) :\iff a < n \land b < m$.
   - For all $a, b$, `InS S a b` immediately yields `a < n ∧ b < m`, i.e., $C_0(a, b)$ (`InS_bound`, line 359 / 496).
   - `Closed n m C_0` holds vacuously: given `i < n` and `j < m`, the conclusion `C_0 i j` is literally `i < n ∧ j < m`.
   Instantiating `Contam S i j` with $C = C_0$ gives `Contam S i j → i < n ∧ j < m`. Hence `¬ Contam S i j` whenever `n ≤ i` or `m ≤ j`.

2. **Can omitting upper-bound guards in `Threat` still cause `Contam S` to include more in-grid cells than the strictly-in-grid version?**
   This is subtler than (1): because `Closed n m C` requires closure even under off-grid premises in `Threat`, fewer predicates `C : ℕ → ℕ → Prop` satisfy `Closed n m C` than satisfy the strictly-in-grid closure `ClosedGrid n m C` (defined using `ThreatGrid n m C i j`, which adds `i + 1 < n` wherever `i + 1` occurs and `j + 1 < m` wherever `j + 1` occurs). Intersecting over fewer predicates could *a priori* enlarge `Contam S`.

   **Proof that it does NOT (`Contam S i j ↔ ContamGrid S i j`):**
   - ($\Leftarrow$) Clearly `ThreatGrid n m C i j → Threat C i j`, so `Closed n m C → ClosedGrid n m C`. Hence any `C` containing `InS S` and satisfying `Closed n m C` also satisfies `ClosedGrid n m C`, so `ContamGrid S i j → Contam S i j`.
   - ($\Rightarrow$) Let `C : ℕ → ℕ → Prop` satisfy `∀ a b, InS S a b → C a b` and `ClosedGrid n m C`. Define the grid-truncated predicate
     $$C'(a, b) :\iff a < n \land b < m \land C(a, b).$$
     - `InS S a b → C' a b` holds because `InS S a b` implies `a < n ∧ b < m` and `C a b`.
     - `Closed n m C'` holds: assume `i < n`, `j < m`, and `Threat C' i j`. In every disjunct (a)–(h) of `Threat C' i j`, every premise of the form `C' (i+1) _` unpacks to `i + 1 < n ∧ ... ∧ C (i+1) _`, and every premise `C' _ (j+1)` unpacks to `... ∧ j + 1 < m ∧ C _ (j+1)`. Therefore `Threat C' i j` implies `ThreatGrid n m C i j`. By `ClosedGrid n m C`, this gives `C i j`, and combined with `i < n` and `j < m` gives `C' i j`.
     Instantiating `Contam S i j` at `C'` yields `C' i j`, hence `C i j`. Thus `Contam S i j → ContamGrid S i j`. $\square$

*Minor hygiene note:* While `Contam` and `Contaminating` are completely unaffected, `Closed n m C` *as a standalone definition* is slightly stronger than `ClosedGrid n m C` on predicates `C` that are `True` outside `[0, n) × [0, m)`.

---

### 4. `Contam` / `Contaminating` vs. Algorithm 1

**Result: Exact equivalence.**

The paper defines the propagation process in Algorithm 1 (`paper.txt`, lines 187–200 and lines 239–241):
> `Algorithm 1 Power Contamination Process.`
> `Require: An initial contaminating set of cells S ⊆ Vn,m`
> `Ensure: The final contaminated set of cells C(S) ⊆ Vn,m`
> `1: initialize C(S) ← S;`
> `2: while there exists a cell u ∈ Vn,m \ C(S) such that condition (i) or (ii) is satisfied with respect to C(S) do`
> `3: C(S) ← C(S) ∪ {u};`
> `4: end while`
> `5: return C(S).`
> `A subset of cells S ⊆ Vn,m is called a contaminating set (or a feasible solution to the power contamination problem) if a full contamination of G(n, m) can be achieved from S under the contamination rules (a)–(h).`
> ...
> `Let X ⊆ Vn,m be a set of cells. We say that X fully contaminates the grid G(n, m) if C(X) = Vn,m .`

Lean defines (`PowerContamination2xOdd.lean` lines 332–336; `PowerContaminationOddSquare.lean` lines 469–473):
```lean
def Contam {n m : ℕ} (S : Finset (Fin n × Fin m)) (i j : ℕ) : Prop :=
  ∀ C : ℕ → ℕ → Prop, (∀ a b, InS S a b → C a b) → Closed n m C → C i j

def Contaminating {n m : ℕ} (S : Finset (Fin n × Fin m)) : Prop :=
  ∀ p : Fin n × Fin m, Contam S p.1 p.2
```

**Proof of equivalence (under the coordinate bijection $\phi(i, j) = (i+1, j+1)$ between `Fin n × Fin m` and $V_{n,m}$):**
1. **Termination:** Since $|V_{n,m}| = nm$ is finite and each loop iteration strictly increases $|C_t|$, every execution of Algorithm 1 starting from $C_0 = S$ terminates in some $T \le nm - |S|$ steps at a set $C_T \subseteq V_{n,m}$.
2. **`Contam S ⊆ C_T`:** Define $D_T(i, j) :\iff i < n \land j < m \land (i+1, j+1) \in C_T$. Clearly `InS S a b → D_T a b` (since $S = C_0 \subseteq C_T$). Because the `while` loop terminated, no cell $u \in V_{n,m} \setminus C_T$ satisfies Condition (i) or (ii) with respect to $C_T$; by Items 1–3, this means no $(i, j)$ with $i < n, j < m$ and `Threat D_T i j` lies outside $D_T$. Thus `Closed n m D_T` holds, so `Contam S i j → D_T i j`.
3. **`C_T ⊆ Contam S`:** Let $D : \mathbb{N} \to \mathbb{N} \to \mathrm{Prop}$ be any predicate with `∀ a b, InS S a b → D a b` and `Closed n m D`. By induction on $t \in \{0, \dots, T\}$, we show $(i+1, j+1) \in C_t \implies D(i, j)$:
   - Base case $t = 0$: $(i+1, j+1) \in S \iff \mathrm{InS}\ S\ i\ j \implies D(i, j)$.
   - Step $t \to t+1$: $C_{t+1} = C_t \cup \{u_t\}$ where $u_t = (i+1, j+1) \in V_{n,m} \setminus C_t$ is threatened by $C_t$. Viewing $C_t$ as a 0-indexed predicate $D_t$ (false off-grid), we have `Threat D_t i j` (by Items 1–2) and `∀ a b, D_t a b → D a b` (by IH). Because `Threat` is monotone (`Threat_mono`, line 338 / 475), `Threat D i j` holds, so `Closed n m D` yields $D(i, j)$.
   Hence for every $(i+1, j+1) \in C_T$, `Contam S i j` holds.
4. **Confluence & `Contaminating`:** Combining (2) and (3), every run of Algorithm 1 produces the *same* final set $C(S) = C_T$ regardless of choice order, equal to $\{(i+1, j+1) : \mathrm{Contam}\ S\ i\ j\}$ (which lies inside $V_{n,m}$ by Item 3). Therefore `Contaminating S` (`∀ p : Fin n × Fin m, Contam S p.1 p.2`) holds if and only if $C(S) = V_{n,m}$. $\square$

---

### 5. Final statements (Conjectures 2 and 3)

#### Definitions of $\gamma_c$, optimal solution, and $\alpha_{n,m}$ in the paper
- `paper.txt`, lines 202–203:
  > `γc (G(n, m)) = min {|S| | S ⊆ Vn,m is a contaminating set of G(n, m)} .`
  > `If |S| = γc (G(n, m)), then S is called an optimal solution to the PCP.`
- `paper.txt`, lines 632–643 (Theorem 1):
  > `γc (G(n, m)) = ⌈m/2⌉ + 1, if n = 2 and m is odd; ⌊m/2⌋ + 1, otherwise.`
  (Thus $\gamma_c(G(2, 2k+1)) = k + 2$ for $k \ge 1$, also stated explicitly at line 926; and $\gamma_c(G(2k+1, 2k+1)) = k + 1$ for $k \ge 0$, also stated at lines 1147 and 1338–1343.)
- `paper.txt`, lines 718–724:
  > `... compute or characterize the number αn,m of optimal solutions ... for each grid G(n, m), we systematically examined all configurations of γc (G(n, m)) initially contaminated cells among the nm cells of the grid, that is, all C(nm, γc(G(n,m))) candidate configurations, and counted those that lead to full contamination.`
  This confirms $\alpha_{n,m}$ counts **labeled subsets** of $V_{n,m}$ (not equivalence classes modulo grid symmetry; also confirmed by Table 1 and Table 3).

#### Conjecture 2 (`PowerContamination2xOdd.lean`)
- **Paper (`paper.txt`, lines 983–989):**
  > `Conjecture 2. For every integer k ≥ 1, we have α_{2,2k+1} = (k + 1)(3k + 2)2^{k−1}. (13)`
  > `Equivalently, the sequence (α_{2,2k+1})_{k≥1} coincides with A084857 shifted by one index, namely α_{2,2k+1} = A084857(k + 1).`
  Values in Table 1 (`paper.txt`, lines 768, 777, 790, 807): $\alpha_{2,3}=10$, $\alpha_{2,5}=48$, $\alpha_{2,7}=176$, $\alpha_{2,9}=560$, matching $(k+1)(3k+2)2^{k-1}$ for $k=1,2,3,4$.
- **Lean (`PowerContamination2xOdd.lean`, lines 886–916):**
  ```lean
  theorem conj2_lower (k : ℕ) (S : Finset (Fin 2 × Fin (2*k+1))) (hS : Contaminating S) :
      k + 2 ≤ S.card

  theorem conj2_count (k : ℕ) (hk : 1 ≤ k) :
      (univ.filter (fun S : Finset (Fin 2 × Fin (2*k+1)) => S.card = k + 2 ∧ Contaminating S)).card
        = (k+1)*(3*k+2)*2^(k-1)

  theorem conj2_exists (k : ℕ) (hk : 1 ≤ k) :
      ∃ S : Finset (Fin 2 × Fin (2*k+1)), Contaminating S ∧ S.card = k + 2
  ```
- **Audit checks:**
  - **Orientation:** `Fin 2 × Fin (2*k+1)` has $n = 2$ rows and $m = 2k+1$ columns (`InS`, line 329), matching the paper's horizontal convention $m \ge n \ge 1$ for $k \ge 1$. (Moreover, rules (a)–(h) are invariant under transpose.)
  - **Range of $k$:** `conj2_count` and `conj2_exists` require `1 ≤ k`, matching Conjecture 2's $k \ge 1$ (and ensuring `k - 1` in `2^(k-1)` has no `ℕ`-subtraction truncation; at $k = 0$, $G(2, 1)$ has $\alpha_{2,1} = 1$ whereas `(0+1)*(3*0+2)*2^(0-1)` in `ℕ` would evaluate to `2`). `conj2_lower` holds for all `k : ℕ` (true even at $k = 0$: $G(2,1)$ needs all 2 cells).
  - **Optimality:** `conj2_lower` + `conj2_exists` together prove $\gamma_c(G(2, 2k+1)) = k + 2$ for every $k \ge 1$, so `S.card = k + 2 ∧ Contaminating S` is equivalent to "optimal solution."
  - **Finset vs. set:** `univ : Finset (Finset (Fin 2 × Fin (2*k+1)))` is the exact powerset of the $2 \times (2k+1)$ grid (unique `Fintype` instance on `Finset`), so `.card` of the filter is exactly $\alpha_{2, 2k+1}$.

#### Conjecture 3 (`PowerContaminationOddSquare.lean`)
- **Paper (`paper.txt`, lines 1137–1142):**
  > `Conjecture 3. For all integers k ≥ 1, we have α_{2k+1,2k+1} = A006318(k), (14) where A006318(k) denotes the k-th Large Schröder number.`
  Values in Table 1 (`paper.txt`, lines 762, 769, 780, 795, 814): $\alpha_{1,1}=1$, $\alpha_{3,3}=2$, $\alpha_{5,5}=6$, $\alpha_{7,7}=22$, $\alpha_{9,9}=90$ (also explicitly stated for $G(7,7)$ and $G(9,9)$ at lines 1147–1152).
- **Lean (`PowerContaminationOddSquare.lean`, lines 390–392, 430–431, 1514–1523):**
  ```lean
  def schroeder : ℕ → ℕ
    | 0 => 1
    | n+1 => schroeder n + ∑ k : Fin (n+1), schroeder k.val * schroeder (n - k.val)

  theorem schroeder_values : schroeder 1 = 2 ∧ schroeder 2 = 6 ∧ schroeder 3 = 22 ∧ schroeder 4 = 90

  theorem conj3_lower (k : ℕ) (S : Finset (Fin (2*k+1) × Fin (2*k+1))) (hS : Contaminating S) :
      k + 1 ≤ S.card

  theorem conj3_count (k : ℕ) :
      ((Finset.univ : Finset (Finset (Fin (2*k+1) × Fin (2*k+1)))).filter
        (fun S => S.card = k + 1 ∧ Contaminating S)).card = SepPerm.schroeder k
  ```
- **Audit checks:**
  - **`SepPerm.schroeder` matches OEIS A006318:** The recurrence $r_0 = 1$, $r_{n+1} = r_n + \sum_{k=0}^{n} r_k r_{n-k}$ satisfies $x R(x)^2 + (x-1)R(x) + 1 = 0$, giving $R(x) = \frac{1 - x - \sqrt{1 - 6x + x^2}}{2x} = 1 + 2x + 6x^2 + 22x^3 + 90x^4 + 394x^5 + \cdots$, which is exactly the large Schröder sequence A006318($k$). In `Fin (n+1)`, `k.val ≤ n`, so `n - k.val` never underflows; `schroeder_zero` (`1`) and `schroeder_values` (`2, 6, 22, 90`) match Table 1 at $k = 0, 1, 2, 3, 4$.
  - **Range of $k$:** Both `conj3_lower` and `conj3_count` hold for all `k : ℕ` ($k \ge 0$), strictly covering Conjecture 3's $k \ge 1$ (and correctly capturing $G(1,1)$ at $k = 0$: $\gamma_c = 1, \alpha_{1,1} = 1 = r_0$).
  - **Finset vs. set:** `Finset.univ` is explicitly typed as `Finset (Finset (Fin (2*k+1) × Fin (2*k+1)))`, counting all labeled subsets of the $(2k+1)\times(2k+1)$ grid of size $k+1$ that contaminate the grid.
  - **Minor omission (`conj3_exists`):** Unlike `PowerContamination2xOdd.lean`, `PowerContaminationOddSquare.lean` does **not** explicitly state `schroeder_pos : 0 < SepPerm.schroeder k` or `conj3_exists : ∃ S, Contaminating S ∧ S.card = k + 1`. Consequently, the docstring on line 1520 (`of size k+1 (the minimum, by conj3_lower)`) is slightly imprecise: `conj3_lower` alone proves only the lower bound `k + 1 ≤ S.card`, whereas proving $\gamma_c(G(2k+1, 2k+1)) = k + 1$ also needs existence of a contaminating set of size $k + 1$. However, `SepPerm.schroeder k ≥ 1` is immediate by a 1-line induction from `schroeder 0 = 1` and `schroeder (n+1) ≥ schroeder n`, so `conj3_count` + `conj3_lower` already mathematically imply both `conj3_exists` and $\gamma_c(G(2k+1, 2k+1)) = k + 1$.

---

### 6. Other specification and adversarial checks

1. **Axioms / soundness escapes:** A grep of both files confirms zero occurrences of `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`, `partial`, `opaque`, custom `instance`, or custom `notation`/`macro`. Both files open `Classical` (for decidability in `Finset.filter`), which does not alter the mathematical set or cardinality of filtered subsets.
2. **Duplicated model definitions:** `Threat`, `Closed`, `InS`, `Contam`, and `Contaminating` are duplicated in `PC2G` (`PowerContamination2xOdd.lean`, lines 314–336) and `PCBox` (`PowerContaminationOddSquare.lean`, lines 451–473). A `diff` confirms they are byte-for-byte identical, so there is no divergence between the two formalizations, only a maintenance risk if edited independently.
3. **No unified `gamma_c` / `Optimal` / `alpha` predicate:** Neither file defines `Optimal S := Contaminating S ∧ ∀ T, Contaminating T → S.card ≤ T.card` and states `(univ.filter Optimal).card = ...` directly. Instead, optimality is split across `conj*_lower`, existence (explicit in `conj2_exists`, implicit via `schroeder k ≥ 1` in `conj3_count`), and `conj*_count` at the hardcoded size (`k + 2` or `k + 1`). This is mathematically equivalent to stating `(univ.filter Optimal).card = ...`, just slightly less self-contained for a reader checking only the final theorem signatures.
4. **Meta-level vs. in-Lean specification bridges:** Lean directly defines `Contam` as the impredicative closure under rules (a)–(h), without formalizing inside Lean (a) an executable/inductive Algorithm 1 and its equality with `Contam`, or (b) Conditions (i)/(ii) via Moore/von Neumann neighborhoods and their equivalence with `Threat`. As proved in Items 2–4, both equivalences hold unconditionally, so this does not weaken the results; it simply places those two bridges in the trusted-specification review rather than inside the Lean kernel.
5. **Conjecture 3 pattern-avoidance discussion:** Following Conjecture 3, the paper remarks (`paper.txt`, lines 1153–1158) that optimal solutions on $G(2k+1, 2k+1)$ appear to correspond to $(2413, 3142)$-avoiding permutations. Lean's `PCBox.thmB` (lines 1464–1467) instead characterizes optimal configurations via **separable permutations** (`SepPerm.IsSep`, lines 18–21, built inductively by direct/skew sums `⊕`/`⊖`) without formalizing the classical equivalence between separability and $(2413, 3142)$-avoidance. Because Conjecture 3 itself (`paper.txt`, lines 1137–1142) asserts only the enumerative equality $\alpha_{2k+1,2k+1} = \mathrm{A006318}(k)$, this does not weaken Conjecture 3.

---

## Recommended Fixes

None of the items below are soundness bugs; all are optional specification-hardening improvements to make the Lean statements completely self-documenting and minimize the trusted specification surface:

1. **Add `schroeder_pos` and `conj3_exists` to `PowerContaminationOddSquare.lean`:** Mirror `PC2F.conj2_exists` by explicitly proving `0 < SepPerm.schroeder k` and `conj3_exists (k : ℕ) : ∃ S : Finset (Fin (2*k+1) × Fin (2*k+1)), Contaminating S ∧ S.card = k + 1` (and update the docstring on line 1520 to cite both `conj3_lower` and `conj3_exists`).
2. **State single-theorem `Optimal` corollaries in both files:** Define
   ```lean
   def Optimal {n m : ℕ} (S : Finset (Fin n × Fin m)) : Prop :=
     Contaminating S ∧ ∀ T : Finset (Fin n × Fin m), Contaminating T → S.card ≤ T.card
   ```
   and derive `(univ.filter Optimal).card = (k+1)*(3*k+2)*2^(k-1)` (for `1 ≤ k`) and `(univ.filter Optimal).card = SepPerm.schroeder k` (for all `k`) as 5-line corollaries, eliminating any need for a reader to combine `*_lower`, `*_exists`, and `*_count` mentally.
3. **Add upper-bound guards to `Threat` (or parameterize `Threat n m`):** Adding `i + 1 < n` and `j + 1 < m` wherever `i + 1` or `j + 1` appears makes `Closed n m C` visibly independent of off-grid values without needing the truncation argument of Item 3.
4. **Deduplicate the core model and (optionally) formalize the bridges:** Factor `Threat`, `Closed`, `InS`, `Contam`, `Contaminating` into a shared module imported by both files, and optionally prove inside Lean (a) equivalence of `Threat` with Conditions (i)/(ii) on `Fin n × Fin m` and (b) equivalence of `Contam` with a finite-step fixed-point iteration matching Algorithm 1.
