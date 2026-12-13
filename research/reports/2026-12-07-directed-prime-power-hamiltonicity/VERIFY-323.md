# VERIFY-323: verification and PDF lane for math-proofs PR #323

**Verdict: PASS at the verified-proof + PDF bar, at component scope.** This is the scope the dossier itself claims.

The dossier's Lean file builds fresh from a clean state with exit 0 and no warnings. Every check on it is clean:

- 0 `sorry`/`admit`/`native_decide`/`axiom`.
- All axiom closures are within {`propext`, `Classical.choice`, `Quot.sound`}.
- Kernel replay (`leanchecker`) exits 0.
- The independent checker `nanoda` re-checks the declarations with 0 errors.

`paper.pdf` was built: 9 pages, 0 TeX warnings.

**Scope caveat, stated so it cannot be read as more:** the headline theorem is **not** Lean-verified, and no Lean statement of it exists. That theorem says every finite strongly connected vertex-transitive digraph of order p^n has a directed Hamilton cycle. Its proof is a **written proof** that depends on lemmas of the arXiv preprint Maghsoudi–Marušič–Miraftab, arXiv:2611.13415v1. The Lean file verifies only the 13 lifting/transport declarations, which is exactly what README line 23 says ("These are components only").

---

## 1. Provenance

| Item | Value |
|---|---|
| Lane | `math-verify-323`, brief `/tmp/brief-math-verify-323.md` |
| Host / date | nibbles (Linux x86_64), 2026-12-09 (UTC 23:03–23:30) |
| PR | math-proofs #323, "Directed prime-power Hamiltonicity: literature-derived corollary and checked lifting lemmas" |
| Head checked | `ed5d0b27ff66d4b08094e45982496df95c1a15ea` (detached; HEAD unchanged at end) |
| PR diff | 2 files added: `DirectedPrimePowerLift.lean` (130 lines) and `README.md` (24 lines); parent `c8cec2d7c` |
| Dossier | `research/reports/2026-12-07-directed-prime-power-hamiltonicity/` |
| Worktree | `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-323` |
| Toolchain | `leanprover/lean4:v4.35.0`, from `lean/lean-toolchain`; Lean commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; Lake 5.0.0-src+eb6cafb |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` (from `lean/lakefile.lean` and `lean/lake-manifest.json`) |
| Deps (manifest = checked out) | plausible `dfa4f381`, LeanSearchClient `d6b4c7be`, importGraph `a41f0e9a`, proofwidgets `df72b022`, aesop `4a174c49`, Qq `dce0ad79`, batteries `66e46918`, Cli `c24fe607` |
| Source SHA-256 | `42a0bf23c263a4de9c82a3fc94f0c330c16c6b5d9ef0a44801102801a0b66997  DirectedPrimePowerLift.lean` |

## 2. Scope: what is claimed

From `README.md`:

- **Theorem (written proof, not Lean).** Let p be prime and n ≥ 1, and let X be a finite strongly connected vertex-transitive digraph with |V(X)| = p^n. Then X has a directed Hamilton cycle. The case p^n = 2 is included: the two opposite arcs form the cycle.
- **Extension (written).** Weak connectivity suffices, because a finite weakly connected vertex-transitive digraph is strongly connected (condensation argument).
- **Nature of the claim.** It is an immediate directed adaptation of [MMM26] (arXiv:2611.13415v1, 10 Nov 2026), "rather than an independent priority claim". There is no claim to the general Lovász question, no claim of a full Lean certificate, and no claim of peer review.
- **Lean (README line 23).** The file checks Hamilton-cycle transport, the exact group-action arc relation, a cyclic-layer matching permutation containing any given arc, return paths via finiteness, and weak-to-strong reachability for layers. In the README's words: "These are components only. The group reduction, source Lemma 2.4 and Lemma 3.6, and full induction are not formalized in this file."

**Verified scope:** the Lean component claims are verified as stated, with details in §3–§7. The headline theorem's proof was checked by reading only: it is sound given the cited lemmas, and the lemma statements were checked against the source text (§8). The source lemmas' own proofs were **not** re-verified. That makes the headline theorem a literature-dependent written result, not a machine-checked one.

## 3. Lean build from clean state

Setup: `export PATH="$HOME/.elan/bin:$PATH"`, needed because elan is not on the non-login PATH. Abbreviations:
`W=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-323`, `D=$W/research/reports/2026-12-07-directed-prime-power-hamiltonicity`, `S=/tmp/claude-1000/s/124718791080/scratchpad`, `B=$S/build`.

**Clean state.**

- The worktree had no `lean/.lake` at all before this lane.
- `find $W -name '*.olean' -not -path '*/.lake/packages/*'` found only Lake's own `lakefile.olean` config files, and no artifact named `DirectedPrimePower*` exists anywhere outside the source.
- The dossier file is not a Lake target, so there were no stale module oleans to remove.
- The compile outputs went to a freshly created `$B` (`rm -rf $B && mkdir -p $B`).

| # | Command, run from `$W/lean` | Exit | Wall / max RSS | Result |
|---|---|---|---|---|
| 1 | `lake exe cache get` | **0** | 56.7 s / 0.96 GB | 9 packages cloned at manifest revs. "Decompressing 9030 already-cached file(s)… No files to download". 8643 Mathlib `.olean` present. **Mathlib not rebuilt.** |
| 2 | `lake env lean $D/DirectedPrimePowerLift.lean` | **0** | 174.2 s / 5.6 GB | No errors, no warnings. Output is exactly the 11 `#print axioms` lines in §5.1. |
| 3 | `lake env lean -R $D -o $B/DirectedPrimePowerLift.olean -i $B/DirectedPrimePowerLift.ilean $D/DirectedPrimePowerLift.lean` | **0** | 16.5 s / 6.6 GB | Same 11 lines. `.olean` SHA-256 `6d64e7665967d4ab34a0086bd5feb0c61216bf86a8e07e595933fb4dd9a45f38`. |
| 4 | `lake env bash -c 'LEAN_PATH="$LEAN_PATH:'$B'" leanchecker DirectedPrimePowerLift'` | **0** | 9.4 s | Kernel replay of the module's declarations; silent success. |
| 5 | `lake env bash -c 'LEAN_PATH="$LEAN_PATH:'$B'" lean '$S/audit/AuditDirectedPrimePower.lean` | **0** | 11.4 s | Independent audit harness (§5.2, §7.3; source in Appendix A). |
| 6 | `lake env bash -c 'LEAN_PATH="$LEAN_PATH:'$B'" leanexport DirectedPrimePowerLift -- <13 decl names>' > $S/export/dpp.ndjson` | **0** | 7.7 s | 241,522 lines, 12.8 MB, SHA-256 `37538197…ce4477a`. |
| 7 | `~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/nanoda_bin $S/export/nanoda.json` | **0** | 0.4 s | `Checked 4043 declarations with no errors` (§6). |

Row 7's first attempt exited 101 because my config used `null` where nanoda requires a boolean in `pp_options`. That was a config-parse error in my file, not a checker finding; it was fixed (Appendix B) and rerun.

## 4. Trust-escape scan

Sorry count: **0**.

```text
+ grep -nE '\b(sorry|admit|native_decide|axiom)\b' DirectedPrimePowerLift.lean
rc=1 (no match)
+ grep -nE 'sorryAx|ofReduceBool|trustCompiler|implemented_by|@\[extern|\bunsafe\b|\bopaque\b|\bpartial\b|set_option|skipKernelTC|\bmacro\b|\belab\b|\bnotation\b|local instance|attribute \[|@\[|decide' DirectedPrimePowerLift.lean
rc=1 (no match)
+ grep -nE '^\s*--|/-|"' DirectedPrimePowerLift.lean   (comments/strings)
rc=1 (none, so the scan covers the whole text)
```

- **Build warnings:** none in run 2 or run 3, including no "declaration uses 'sorry'".
- **Declarations (13):** `def` Hamiltonian (l.4), LayerArc (l.76), matchingPerm (l.69); `theorem` hamiltonian_map (l.8), layer_arc_iff (l.14), lift_of_cycle (l.22), perm_walk (l.37), matching_returns (l.46), reverse_each_arc (l.60), layer_arc_matching (l.80), layer_arcs_return (l.101), weak_walk_to_directed (l.110), weakly_connected_layers_strong (l.121).

## 5. Axioms

### 5.1 The file's own `#print axioms` (build output, verbatim, run 2)

```text
'DirectedPrimePower.hamiltonian_map' depends on axioms: [propext, Quot.sound]
'DirectedPrimePower.layer_arc_iff' depends on axioms: [propext]
'DirectedPrimePower.lift_of_cycle' depends on axioms: [propext, Quot.sound]
'DirectedPrimePower.perm_walk' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectedPrimePower.matching_returns' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectedPrimePower.reverse_each_arc' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectedPrimePower.matchingPerm' depends on axioms: [propext, Quot.sound]
'DirectedPrimePower.layer_arc_matching' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectedPrimePower.layer_arcs_return' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectedPrimePower.weak_walk_to_directed' does not depend on any axioms
'DirectedPrimePower.weakly_connected_layers_strong' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 5.2 Independent enumeration of every constant in the module (audit harness, verbatim)

The harness reads the module's own `.olean` constant list (`constNames` and `extraConstNames`), so nothing the file does or does not `#print` is missed. It runs `collectAxioms` on each constant and flags any `axiom` declaration, any unsafe constant, or any axiom outside the standard three.

```text
17 constants (+5 extra) in DirectedPrimePowerLift
def DirectedPrimePower.Hamiltonian unsafe=false axioms=[Quot.sound, propext]
theorem DirectedPrimePower.Hamiltonian._proof_1 unsafe=false axioms=[Quot.sound, propext]
theorem DirectedPrimePower.Hamiltonian._proof_2 unsafe=false axioms=[Quot.sound, propext]
def DirectedPrimePower.LayerArc unsafe=false axioms=[Quot.sound]
theorem DirectedPrimePower.hamiltonian_map unsafe=false axioms=[Quot.sound, propext]
theorem DirectedPrimePower.layer_arc_iff unsafe=false axioms=[propext]
theorem DirectedPrimePower.layer_arc_matching unsafe=false axioms=[Classical.choice, Quot.sound, propext]
theorem DirectedPrimePower.layer_arcs_return unsafe=false axioms=[Classical.choice, Quot.sound, propext]
theorem DirectedPrimePower.lift_of_cycle unsafe=false axioms=[Quot.sound, propext]
def DirectedPrimePower.matchingPerm unsafe=false axioms=[Quot.sound, propext]
(no ConstantInfo) DirectedPrimePower.matchingPerm._boxed
theorem DirectedPrimePower.matchingPerm._proof_1 unsafe=false axioms=[Quot.sound, propext]
theorem DirectedPrimePower.matchingPerm._proof_2 unsafe=false axioms=[Quot.sound, propext]
(no ConstantInfo) DirectedPrimePower.matchingPerm._redArg
(no ConstantInfo) DirectedPrimePower.matchingPerm._redArg._boxed
(no ConstantInfo) DirectedPrimePower.matchingPerm._redArg._lam_0
(no ConstantInfo) DirectedPrimePower.matchingPerm._redArg._lam_1
theorem DirectedPrimePower.matching_returns unsafe=false axioms=[Classical.choice, Quot.sound, propext]
theorem DirectedPrimePower.perm_walk unsafe=false axioms=[Classical.choice, Quot.sound, propext]
theorem DirectedPrimePower.reverse_each_arc unsafe=false axioms=[Classical.choice, Quot.sound, propext]
theorem DirectedPrimePower.weak_walk_to_directed unsafe=false axioms=[]
theorem DirectedPrimePower.weakly_connected_layers_strong unsafe=false axioms=[Classical.choice, Quot.sound, propext]
AUDIT OK: no axiom declarations, no unsafe constants, every axiom closure ⊆ [propext, Classical.choice, Quot.sound]
```

The 5 "extra" names are compiler-generated IR auxiliaries for `matchingPerm`, which have no kernel declaration. The two definitions the file does not print, `Hamiltonian` and `LayerArc`, are also standard-only.

## 6. Kernel re-checks

- **`leanchecker` (Lean v4.35.0):** replayed `DirectedPrimePowerLift` from the freshly compiled `.olean`. Exit 0, no output.
- **`nanoda` 0.4.19**, an independent Rust type checker shipped with the toolchain. It ran on the `leanexport` dump of the 13 declarations plus their full dependency closure. The config allowed exactly `["propext","Classical.choice","Quot.sound"]`, with `unpermitted_axiom_hard_error: true`. Output tail:

  ```text
  axiom Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} :
  axiom propext {a b : Prop} : Iff a b → Eq a b
  axiom Classical.choice.{u} {α : Sort u} : Nonempty α → α
  Checked 4043 declarations with no errors
  ```

  nanoda's independent pretty-print of `Hamiltonian`, `lift_of_cycle`, `layer_arc_matching` and `weakly_connected_layers_strong` matches the elaborated statements in §7.1.

## 7. Statement fidelity

### 7.1 Elaborated statements (audit `#check`/`#print`, abbreviated `DirectedPrimePower.` prefix)

```text
def Hamiltonian {V} (R : V → V → Prop) : Prop :=
  ∃ n, ∃ (hn : 2 ≤ n), ∃ e : Fin n ≃ V, ∀ i : Fin n, R (e i) (e ⟨(↑i + 1) % n, _⟩)
def LayerArc [Group G] (ν : Equiv.Perm I) (S : I → G → Prop) (p q : G × I) : Prop :=
  q.2 = ν p.2 ∧ ∃ s, S p.2 s ∧ q.1 = p.1 * s
def matchingPerm [Group G] (ν : Equiv.Perm I) (s : I → G) : Equiv.Perm (G × I) :=
  { toFun := fun p => (p.1 * s p.2, ν p.2), invFun := fun q => (q.1 * (s (ν.symm q.2))⁻¹, ν.symm q.2), .. }
hamiltonian_map : (e : V ≃ W) → (∀ x y, R x y → S (e x) (e y)) → Hamiltonian R → Hamiltonian S
layer_arc_iff [Group G] [MulAction G V] (R) (v : I → V) :
  (∀ g x y, R (g • x) (g • y) ↔ R x y) → ∀ g h i j, R (g • v i) (h • v j) ↔ R (v i) ((g⁻¹ * h) • v j)
lift_of_cycle [Group G] [MulAction G V] (R) (next : I → I) (v : I → V) (e : G × I ≃ V) :
  (∀ p, e p = p.1 • v p.2) → (∀ g x y, R (g • x) (g • y) ↔ R x y) →
  Hamiltonian (fun p q => q.2 = next p.2 ∧ R (v p.2) ((p.1⁻¹ * q.1) • v q.2)) → Hamiltonian R
perm_walk (σ : Equiv.Perm V) : (∀ x, R x (σ x)) → ∀ x n, Relation.ReflTransGen R x ((σ ^ n) x)
matching_returns [Finite V] (σ) : (∀ x, R x (σ x)) → ∀ x, Relation.ReflTransGen R (σ x) x
reverse_each_arc [Finite V] : (∀ x y, R x y → ∃ σ : Equiv.Perm V, σ x = y ∧ ∀ z, R z (σ z)) →
  ∀ x y, R x y → Relation.ReflTransGen R y x
layer_arc_matching [Group G] (ν) (S) : (∀ i, ∃ s, S i s) →
  ∀ p q, LayerArc ν S p q → ∃ σ, σ p = q ∧ ∀ z, LayerArc ν S z (σ z)
layer_arcs_return [Group G] [Finite G] [Finite I] (ν) (S) : (∀ i, ∃ s, S i s) →
  ∀ p q, LayerArc ν S p q → Relation.ReflTransGen (LayerArc ν S) q p
weak_walk_to_directed : (∀ x y, R x y → Relation.ReflTransGen R y x) →
  Relation.ReflTransGen (fun a b => R a b ∨ R b a) x y → Relation.ReflTransGen R x y
weakly_connected_layers_strong [Group G] [Finite G] [Finite I] (ν) (S) : (∀ i, ∃ s, S i s) →
  (∀ p q, Relation.ReflTransGen (fun a b => LayerArc ν S a b ∨ LayerArc ν S b a) p q) →
  ∀ p q, Relation.ReflTransGen (LayerArc ν S) p q
```

### 7.2 README claims vs Lean: all match, none weakened

| README line 23 claim | Lean | Fidelity |
|---|---|---|
| Hamilton-cycle transport | `hamiltonian_map`, `lift_of_cycle` | Exact. `lift_of_cycle` is the source's final step: the map Ψ(n,i) = n·v_i transports a Hamilton cycle of D(N;m;S_i) to Y. |
| exact group-action arc relation | `layer_arc_iff` | Exact: R(g·v_i, h·v_j) ↔ R(v_i, (g⁻¹h)·v_j) for G-invariant R. |
| cyclic-layer matching permutation containing any given arc | `matchingPerm`, `layer_arc_matching` | Exact, and more general: ν is any permutation of I, not only i ↦ i+1. `LayerArc` with I = Z_m and ν = (+1) is exactly [MMM26, Def. 2.1] (arcs (x,i)→(xs,i+1)); the right-multiplication convention matches the source. |
| return paths via finiteness | `perm_walk`, `matching_returns`, `reverse_each_arc`, `layer_arcs_return` | Exact. |
| weak-to-strong reachability for layers | `weak_walk_to_directed`, `weakly_connected_layers_strong` | Exact. `weak_walk_to_directed` is pairwise, so it also gives "each weak component is strong". |

- **`Hamiltonian` is the right notion of a directed Hamilton cycle.** It requires n ≥ 2 and a bijection `Fin n ≃ V` with consecutive arcs, mod n. So loops never count, and for |V| = 2 both opposite arcs are required, matching the README's p^n = 2 convention.
- **Generality.** No declaration assumes a p-group, vertex-transitivity or a prime-power order; they hold for all groups (finite where stated). That is generality, not weakening. The p-group hypothesis is needed only in [MMM26, Lemma 2.4], which is unformalized.
- **No vacuity or trivializing hypothesis was found.** The hypotheses are invariance of R under G, a bijection `e (g,i) = g • v i`, nonempty label sets, and finiteness. Each is satisfiable and needed. The hypothesis carrying the mathematical content (`hc` in `lift_of_cycle`, `hw` in `weakly_connected_layers_strong`) is exactly the output of the unformalized source lemmas (Lemma 2.4 and Lemma 3.6 respectively), as the README says.
- **The headline theorem has no Lean statement.** The Lean lemmas are not composed into one theorem, and the glue is prose. The README states this explicitly, so it is not an inflation. It does mean a "Lean proof of the theorem" is **not** present.

### 7.3 Non-vacuity witnesses (audit harness, all exit 0, axioms standard)

| Witness | Shows | Axioms |
|---|---|---|
| `n1_three_cycle : Hamiltonian (fun x y : ZMod 3 => y = x + 1)` | `Hamiltonian` is satisfiable | propext, Classical.choice, Quot.sound |
| `n2_loop_not : ¬ Hamiltonian (fun _ _ : Unit => True)` | a loop on one vertex is not a Hamilton cycle | same |
| `n3_single_arc_not : ¬ Hamiltonian (fun x y : Fin 2 => x = 0 ∧ y = 1)` | one arc on two vertices is not enough | same |
| `n3b_two_cycle : Hamiltonian (fun x y : Fin 2 => x ≠ y)` | two opposite arcs are enough (p^n = 2 case) | propext, Quot.sound |
| `n4_lift_instance : Hamiltonian (fun x y : Multiplicative (ZMod 3) => y = x * ofAdd 1)`, proved **via `lift_of_cycle`** with every hypothesis discharged | `lift_of_cycle`'s hypotheses are jointly satisfiable, with a genuine conclusion | propext, Classical.choice, Quot.sound |
| `n5_return_instance`: a `layer_arcs_return` walk (1,1) ⇝ (1,0) over Z_2 × Z_2 | the matching/return lemmas apply concretely | same |

### 7.4 Notes and nits (none blocks the bar)

1. **Version text.** README line 23 says "Lean 4.34.1 checked". The repo pin at this head is `v4.35.0` with Mathlib `56a00585`, after migration commit `19fa073df` (2026-11-28, an ancestor of the head). I verified on the pin, v4.35.0. I did not reproduce a 4.34.1 build, because the shared `~/lean-cache/mathlib-d13f23b7` (v4.34.1) README forbids use when a lane's manifest pins a different Mathlib rev. Mismatch reported as that README asks. The repo-wide `lean/README.md` line 10 is also stale ("v4.34.1", Mathlib `d13f23b7`). That predates this PR.
2. **Source dependencies list.** The README lists Lemmas 2.3, 2.4, 3.3–3.6, Corollary 2.6 and the adapted 3.7. Step 1's regular case also uses the Cayley identification, which is [MMM26, Lemma 3.8] (Sabidussi) in graph form. The README proves its digraph form inline, correctly, but does not list 3.8. The paper cites it.
3. **"directed Lemma 3.5".** README step 4 calls its argument "the directed Lemma 3.5", but [MMM26, Lemma 3.5] is already stated for digraphs (first-hand check, §8). The only real adaptation is in Lemma 3.7, where actual arcs are kept instead of doubled edges. The README says this correctly in its "Verification and boundaries" bullet. The wording in step 4 is harmless.
4. **Peter's review.** README line 22 cites an independent written review by "Peter" (7 Dec 2026). The dossier contains no artifact of it, so this lane could not check it.
5. **Written-proof soundness.** I re-derived Steps 1–5 and the weak-connectivity argument against the source's statements; the paper's §4–§5 give the details. I found no gap, given the cited lemmas:
   - The quotient is loopless, strongly connected and vertex-transitive of order p^(n−a), with 1 ≤ n−a < n.
   - m = |P : NP_v| ≥ p.
   - w preserves Y because w(gv) = δ(g)(gv).
   - S_i is nonempty.
   - Ψ is an isomorphism D(N;m;S_i) ≅ Y.
   - m = 2 gives a genuine directed 2-cycle.
   - The base case n = 1 is the regular case.

## 8. Source-literature check (first-hand)

- **arXiv API** (`export.arxiv.org/api/query?id_list=2611.13415v1`):
  - id `2611.13415v1`, published `2026-11-10T00:51:29Z`
  - title "Hamilton cycles in vertex-transitive graphs of prime-power order"
  - authors Farzad Maghsoudi, Dragan Marušič, Bobby Miraftab; category math.CO
  - These match the README.
- **arXiv HTML** (`arxiv.org/html/2611.13415v1`, fetched page SHA-256 `2a333562…f9c421f`): I extracted the statement text myself. Confirmed:
  - **Def. 2.1:** a digraph with arcs (x,i)→(xs,i+1) and nonempty S_i, with no symmetry condition.
  - **Lemma 2.4:** for a finite p-group A, if D(A;m;S_i) is strongly connected it has a directed Hamilton cycle. No inverse-closure is required, which is the README's key claim.
  - **Cor. 2.6** is Witte's theorem.
  - **Lemma 3.3** (Zhang [15, Lemma 2.3]): 1 < H < P, H ∩ Z(P) = 1 ⇒ w ∈ Z(H) of order p with N ∩ H = 1.
  - **Lemma 3.4** is the minimal transitive p-subgroup lemma, with H ≤ Φ(P) and H ∩ Z(P) = 1.
  - **Lemma 3.5** is already a *digraph* lemma.
  - **Lemma 3.6** concerns a graph F with N ∪ {w} ⊆ Aut(F).
  - **Lemma 3.7** is the graph version (it doubles edges).
  - **Proof of Thm 1.1** ends with the Ψ isomorphism D(N;m;S_i) ≅ Y.
  - **Thm 1.1** is for undirected graphs with p^n ≥ 3. The introduction credits Chen (p^4) and Zhang (p^5) for digraphs, and Marušič (k ≤ 3, Cayley).
- **Crossref** (DOIs verified):
  - Witte, JCTB 40(1):107–112 (1986), `10.1016/0095-8956(86)90068-7`
  - Chen, JCTB 72(1):110–121 (1998), `10.1006/jctb.1997.1796`
  - Zhang, EJC 22(1) #P1.76 (2015), `10.37236/4034`
  - Marušič, Ann. Discrete Math. 27:115–128 (1985), `10.1016/S0304-0208(08)73001-9`
  - Lovász (Problem 11, 1970) was taken from the source's bibliography.
- **Not re-verified:** the source's *proofs* of Lemmas 2.4, 3.5 and 3.6, and Zhang's lemma. [MMM26] is an arXiv v1 preprint; this lane does not know whether it has been refereed.

## 9. Paper

| Item | Value |
|---|---|
| Source | `research/reports/2026-12-07-directed-prime-power-hamiltonicity/paper.tex`, SHA-256 `99cc62ae5718bae26220faa62f711a479af93dbb5683a48a8e608a6ae9f4075e`, ASCII-only |
| PDF | `research/reports/2026-12-07-directed-prime-power-hamiltonicity/paper.pdf` |
| Pages / size | **9 pages**, US letter, **103,546 bytes**, PDF 1.5 |
| SHA-256 | **`b00b98e1b727f9e814630656a9076b6a28a915de1ea50f2fb80500c62899df78`** |
| Metadata | Title "Directed Hamilton cycles in vertex-transitive digraphs of prime-power order"; Author "Derek Blair" |
| TeX route | `pdflatex`, `latexmk`, `xelatex`, `lualatex`, `bibtex` and TinyTeX are **not installed**: none is on PATH, and a filesystem search found none. I used the existing **Tectonic 0.17.0** (XeTeX) at `/usr/lib/chatgpt/resources/tectonic/tectonic`, which ships with an installed app. Nothing was installed. `--only-cached` used the existing `~/.cache/tectonic` bundle, so nothing was downloaded. |
| Command | `(cd $S/tex && /usr/lib/chatgpt/resources/tectonic/tectonic --only-cached --keep-logs --outdir $S/tex paper.tex)`, then `cp $S/tex/paper.pdf $D/paper.pdf`. Only the PDF enters the dossier; no aux or log files. |
| Final run | **exit 0**. TeX log: 0 overfull/underfull boxes, 0 undefined references/citations, 0 missing characters, 0 warnings. |
| Render checks | `pdffonts`: every font embedded (Latin Modern Type 1C subsets, MSBM10). `gs -sDEVICE=nullpage` exit 0. `gs` PNG render of all 9 pages exit 0, and every page was inspected visually. `pdftotext`: 4,592 words, 0 `??`. |

Earlier TeX attempts and their fixes:

- Two attempts exited 1. The offline bundle lacks `ec-lmtt9`, the 9 pt mono font; the fix was to avoid `\footnotesize` tt. It also lacks a Type 1 file for `msam10`; the fix was to replace `\trianglelefteq` with words.
- An intermediate run had overfull lines; they were fixed in the source.

**Contents:**

- Title, author "Derek Blair", date 9 Dec 2026.
- An abstract giving the exact scope, including "not machine-checked end to end".
- §1: context and status levels.
- §2: definitions and the statements, Theorem 2.2 and Corollary 2.3 (weak connectivity), plus a remark on p^n = 2.
- §3: the inputs from [MMM26], lettered A–H with the source numbering.
- §4: the proof in Steps 1–5, faithful to the README and cross-referenced to the Lean names.
- §5: the weak-to-strong argument.
- §6: the Lean section. It covers all 13 declarations in math notation, their role in the proof, an explicit list of what is not formalized, and the verification record: toolchain/Mathlib/SHA, the exit-0 build, an axiom table, leanchecker, nanoda, the audit, the scan and the non-vacuity witnesses.
- §7: scope, priority and review limits.
- References: [MMM26], Witte, Chen, Zhang, Marušič, Lovász.

## 10. Files changed (all uncommitted; HEAD still `ed5d0b27`)

```text
?? research/reports/2026-12-07-directed-prime-power-hamiltonicity/paper.tex
?? research/reports/2026-12-07-directed-prime-power-hamiltonicity/paper.pdf
?? research/reports/2026-12-07-directed-prime-power-hamiltonicity/VERIFY-323.md
!! lean/.lake/   (gitignored; 7.3 GB; created by `lake exe cache get`)
```

No tracked file was modified. The dossier's `README.md` and `DirectedPrimePowerLift.lean` are untouched.

## 11. Notes for the orchestrator

- **Cleanup:** `lean/.lake/` in this worktree (7.3 GB, gitignored) can be removed after harvest. Sibling lanes 329/331/340 reused `math-verify-322`'s `.lake` read-only instead. This lane ran `lake exe cache get`, which cloned the 9 packages from GitHub but decompressed every `.olean` from the existing `~/.cache/mathlib`, with no downloads and no rebuild. The no-fetch rule in `~/lean-cache/mathlib-d13f23b7/README` is scoped to that pin, which this PR does not use.
- **Disk:** 214 GB free on `/` at the end, against a 100 GB floor.
- **Scratch:** logs and scratch artifacts are in `/tmp/claude-1000/s/124718791080/scratchpad/{logs,build,audit,export,tex,dl-arxiv}`. That covers the build logs 00–11, the `.olean`, the audit file, the export, nanoda's config and the TeX log.
- **Writes:** no home-root files, no installs, nothing pushed, no PR or comment activity.
- **Network:** read-only. Lake fetched the git packages; I read the arXiv API, the arXiv HTML and the Crossref API. No project data was sent anywhere.

---

## Appendix A: audit harness (`$S/audit/AuditDirectedPrimePower.lean`, SHA-256 `1f7199b0…11cfff7c`)

```lean
import DirectedPrimePowerLift

open Lean Elab Command

elab "#audit_module " m:ident : command => do
  let env ← getEnv
  let some idx := env.getModuleIdx? m.getId
    | throwError "module {m.getId} is not imported"
  let data := env.header.moduleData[idx.toNat]!
  let names := (data.constNames ++ data.extraConstNames).qsort (·.toString < ·.toString)
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array Name := #[]
  logInfo m!"{data.constNames.size} constants (+{data.extraConstNames.size} extra) in {m.getId}"
  for n in names do
    match env.find? n with
    | none => logInfo m!"(no ConstantInfo) {n}"
    | some ci =>
      let kind := match ci with
        | .axiomInfo _ => "AXIOM" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
        | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
        | .ctorInfo _ => "ctor" | .recInfo _ => "recursor"
      let axs := (← liftCoreM (collectAxioms n)).qsort (·.toString < ·.toString)
      let nonstd := axs.filter (fun a => !standard.contains a)
      if ci matches .axiomInfo _ || ci.isUnsafe || !nonstd.isEmpty then bad := bad.push n
      logInfo m!"{kind} {n} unsafe={ci.isUnsafe} axioms={axs.toList}"
  if bad.isEmpty then
    logInfo m!"AUDIT OK: no axiom declarations, no unsafe constants, every axiom closure ⊆ [propext, Classical.choice, Quot.sound]"
  else
    logError m!"AUDIT FAIL: {bad.toList}"

#audit_module DirectedPrimePowerLift

set_option pp.proofs false
#print DirectedPrimePower.Hamiltonian
#print DirectedPrimePower.LayerArc
#print DirectedPrimePower.matchingPerm
#check @DirectedPrimePower.hamiltonian_map
#check @DirectedPrimePower.layer_arc_iff
#check @DirectedPrimePower.lift_of_cycle
#check @DirectedPrimePower.perm_walk
#check @DirectedPrimePower.matching_returns
#check @DirectedPrimePower.reverse_each_arc
#check @DirectedPrimePower.layer_arc_matching
#check @DirectedPrimePower.layer_arcs_return
#check @DirectedPrimePower.weak_walk_to_directed
#check @DirectedPrimePower.weakly_connected_layers_strong

namespace Audit
open DirectedPrimePower

theorem n1_three_cycle : Hamiltonian (fun x y : ZMod 3 => y = x + 1) :=
  ⟨3, by norm_num, (Equiv.refl (Fin 3) : Fin 3 ≃ ZMod 3), by decide⟩

theorem n2_loop_not : ¬ Hamiltonian (fun _ _ : Unit => True) := by
  rintro ⟨n, hn, e, -⟩
  have h := Fintype.card_congr e
  simp at h
  omega

theorem n3_single_arc_not : ¬ Hamiltonian (fun x y : Fin 2 => x = 0 ∧ y = 1) := by
  rintro ⟨n, hn, e, he⟩
  have h := Fintype.card_congr e
  simp at h
  subst h
  have h0 := (he 0).1
  have h1 := (he 1).1
  exact absurd (e.injective (h0.trans h1.symm)) (by decide)

theorem n3b_two_cycle : Hamiltonian (fun x y : Fin 2 => x ≠ y) :=
  ⟨2, le_refl 2, Equiv.refl _, by decide⟩

abbrev G3 := Multiplicative (ZMod 3)

theorem n4_lift_instance :
    Hamiltonian (fun x y : G3 => y = x * Multiplicative.ofAdd 1) := by
  refine lift_of_cycle (G := G3) (V := G3) (I := Unit)
    (fun x y : G3 => y = x * Multiplicative.ofAdd 1) id (fun _ => 1)
    (Equiv.prodPUnit G3) (fun p => by simp) (fun g x y => by simp [mul_assoc]) ?_
  refine ⟨3, by norm_num,
    ((Equiv.refl (Fin 3) : Fin 3 ≃ ZMod 3).trans Multiplicative.ofAdd).trans
      (Equiv.prodPUnit G3).symm, ?_⟩
  decide

theorem n5_return_instance :
    Relation.ReflTransGen
      (LayerArc (Equiv.addRight (1 : ZMod 2)) (fun _ (_ : Multiplicative (ZMod 2)) => True))
      ((1 : Multiplicative (ZMod 2)), (1 : ZMod 2)) (1, 0) :=
  layer_arcs_return _ _ (fun _ => ⟨1, trivial⟩) (1, 0) (1, 1)
    ⟨by decide, 1, trivial, by simp⟩

end Audit

#print axioms Audit.n1_three_cycle
#print axioms Audit.n2_loop_not
#print axioms Audit.n3_single_arc_not
#print axioms Audit.n3b_two_cycle
#print axioms Audit.n4_lift_instance
#print axioms Audit.n5_return_instance
```

The comments and doc-comments of the original harness file are omitted here. Otherwise the code is identical: a mechanical comparison with comments stripped matched all 84 code lines. The audit's `#print axioms` output:

```text
'Audit.n1_three_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.n2_loop_not' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.n3_single_arc_not' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.n3b_two_cycle' depends on axioms: [propext, Quot.sound]
'Audit.n4_lift_instance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.n5_return_instance' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Appendix B: nanoda configuration (`$S/export/nanoda.json`)

```json
{
  "export_file_path": "/tmp/claude-1000/s/124718791080/scratchpad/export/dpp.ndjson",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_declars": ["DirectedPrimePower.Hamiltonian", "DirectedPrimePower.lift_of_cycle", "DirectedPrimePower.layer_arc_matching", "DirectedPrimePower.weakly_connected_layers_strong"],
  "pp_to_stdout": true,
  "pp_options": {"all": false, "explicit": false, "universes": false, "notation": true, "proofs": false, "indent": 2, "width": 100, "declar_sep": "\n\n"},
  "print_success_message": true
}
```

The 13 exported declaration names, as passed to `leanexport` after `--`:

```text
DirectedPrimePower.Hamiltonian DirectedPrimePower.hamiltonian_map DirectedPrimePower.layer_arc_iff
DirectedPrimePower.lift_of_cycle DirectedPrimePower.perm_walk DirectedPrimePower.matching_returns
DirectedPrimePower.reverse_each_arc DirectedPrimePower.matchingPerm DirectedPrimePower.LayerArc
DirectedPrimePower.layer_arc_matching DirectedPrimePower.layer_arcs_return
DirectedPrimePower.weak_walk_to_directed DirectedPrimePower.weakly_connected_layers_strong
```
