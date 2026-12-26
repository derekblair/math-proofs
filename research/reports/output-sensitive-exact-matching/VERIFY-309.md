# VERIFY-309: verification of math-proofs PR #309

| | |
|---|---|
| PR | #309, "Support-sensitive exact matching for wide integer and sparse large-group labels" |
| Head verified | `642229d60e5aabbd452fef1af275697584b3b678` (detached worktree `worktrees/math-verify-309`, base `master`) |
| Dossier | `research/reports/output-sensitive-exact-matching/` |
| Verifier | lane `math-verify-309` on `nibbles`, 2026-12-09 |
| Bar | Lean proof verified and paper PDF made (Derek, 2026-12-09) |

## Verdict: FAIL at the headline verified-proof + PDF bar

The **headline results have no Lean statement**, so the brief's rule applies: *"if the headline theorem has no Lean statement, verdict is FAIL at headline bar even if ingredients verify."* The headline results are:

- the adaptive exact-target algorithm, which uses at most K+1 queries at primes among the first KB+1;
- the support-enumeration algorithm with its completeness certificate;
- their conditional running time, 2^{n^{o(1)}};
- the vector, group and cycle extensions.

The dossier says this itself: README §6 states "General graph/PIT/runtime composition is a written argument using cited results, not end-to-end Lean."

**Component scope: PASS.** These checks were run first-hand:

- Both Lean files build from a clean state with the repository pin `leanprover/lean4:v4.35.0`, with exit 0 and no warnings.
- They contain zero `sorry`, `admit`, `native_decide` or `axiom`.
- All 19 theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
- The kernel replay (`leanchecker`) passes.
- Each Lean statement faithfully formalizes the number-theoretic ingredient the README attributes to it, and none is vacuous.

**PDF: made, with a caveat.** `paper.pdf` has 11 Letter pages, is 953,751 bytes, and has sha256 `0743d686b5057e1a3af72cfbd3a6fbdcdc8b9dedad02f7c582981b6ae815a678`. **There is no TeX installation on nibbles.** The PDF was therefore generated mechanically from `paper.tex` by a strict LaTeX-subset → HTML+MathML converter and headless Chrome, not by a TeX engine. `paper.tex` has not been compiled by real TeX (details in "Paper" below).

## 1. What the dossier claims (scope stated honestly)

The dossier contains `README.md`, `ModularWitness.lean`, `SignedRadix.lean` and `replay.cjs`. There is no PROOF file. Its claims:

1. **Adaptive exact target (README §1).** Given a modular witness oracle at primes p, a deterministic wrapper decides whether a perfect matching of weight exactly t exists, returning a witness if so. It is never told K = |W| (the number of distinct perfect-matching weights). It makes at most K+1 queries, all at primes among the first KB+1. Instantiated with Goel's group-ring Pfaffian oracle (arXiv:2612.04427, Prop. 3.1) and his *conditional* deterministic PIT, the time is exp2(exp2(O(sqrt(log(L+K+2)) loglog(L+K+4)))). That is 2^{n^{o(1)}} when K ≤ 2^{o((log n)^2/(loglog n)^2)}. With the weaker rate the bound is exp2(exp2(O((log)^{3/4}))).
2. **Support enumeration (README §2).** All of W, with one witness per weight, using O((K+1)^2 B) calls and a completeness certificate. An RP variant is remarked on.
3. **Extensions (README §3–4).**
   - Wide integer vectors via signed radix packing.
   - Exponential-order finite abelian groups via lifting, with K_lift ≤ K_Γ h^d.
   - Exact colour quotas.
   - Vertex-disjoint cycle collections via a matching gadget.
4. **Necessity of sparse support (README §5)** for modular-rejection wrappers.
5. **Scope disclaimers in the README.** Conditional on recent preprints. Not a general subexponential exact-matching algorithm. No novelty or priority claim. The Lean files cover only the number-theoretic and arithmetic core.

The table below sets out what is actually machine-checked. Status values: **Lean** means the statement is a Lean theorem in the dossier; **paper** means it is argued in prose only.

| Claim | Lean declaration(s) | Status |
|---|---|---|
| A nonzero d < 2^(B+1) has at most B divisors in a pairwise-coprime list of moduli ≥ 2 | `product_dvd`, `coprime_product`, `pow_length_le_product`, `collision_count` | **Lean** |
| Union bound and fresh modulus: if \|D\|·B < \|P\|, some p ∈ P divides no d ∈ D | `filter_or_bound`, `covered_bound`, `fresh_modulus` | **Lean** |
| Distinct-witness invariant: a congruent weight is not in the stored list | `congruent_iff_divides`, `new_value` | **Lean** |
| Soundness of NO (an exact match satisfies the congruence) | `any_exact_implies_modular` | **Lean (trivial by design)** |
| Separation, and enumeration completeness certificate | `unknown_separation`, `enumeration_complete` | **Lean** |
| Packing additivity / subtractivity; zero uniqueness for digits with \|d\| < b | `pack_add`, `pack_sub`, `packed_zero` | **Lean** |
| Lift quotient bound and residue/quotient injectivity | `lift_bound`, `lift_injective` | **Lean** |
| Local degree equations of the cycle gadget | `cycle_edge_gate`, `cycle_vertex_gate` | **Lean** |
| Packing injective on [-R,R]^d with b = 2R+1 | (none in dossier; derived by the verifier, see §5) | paper (follows from Lean lemmas) |
| K_lift ≤ K_Γ h^d; cycle gadget support equality; necessity family | none | paper |
| **Algorithms, K+1 query bound, KB+1 prime-index bound, enumeration, running time** | **none** | **paper; runtime conditional on Goel + permanent lower-bound preprints** |

Exact Lean statements (from `#check`, Lean 4.35.0):

```
ModularWitness.collision_count : ∀ (P : List Nat) (d B : Nat), List.Pairwise Nat.Coprime P → (∀ (p : Nat), p ∈ P → 2 ≤ p) →
  0 < d → d < 2 ^ (B + 1) → (List.filter (fun p => ModularWitness.collision p d) P).length ≤ B
ModularWitness.covered_bound : ∀ (P D : List Nat) (B : Nat), List.Pairwise Nat.Coprime P → (∀ (p : Nat), p ∈ P → 2 ≤ p) →
  (∀ (d : Nat), d ∈ D → 0 < d ∧ d < 2 ^ (B + 1)) → (List.filter (ModularWitness.covers D) P).length ≤ D.length * B
ModularWitness.fresh_modulus : ∀ (P D : List Nat) (B : Nat), List.Pairwise Nat.Coprime P → (∀ (p : Nat), p ∈ P → 2 ≤ p) →
  (∀ (d : Nat), d ∈ D → 0 < d ∧ d < 2 ^ (B + 1)) → D.length * B < P.length → ∃ p, p ∈ P ∧ ModularWitness.covers D p = false
ModularWitness.new_value : ∀ (known : List Int) (p : Nat) (w t : Int),
  w % ↑p = t % ↑p → (∀ (x : Int), x ∈ known → ¬p ∣ (x - t).natAbs) → ¬w ∈ known
ModularWitness.unknown_separation : ∀ (P : List Nat) (S : List Int) (w : Int) (B : Nat), List.Pairwise Nat.Coprime P →
  (∀ (p : Nat), p ∈ P → 2 ≤ p) → ¬w ∈ S → (∀ (x : Int), x ∈ S → (w - x).natAbs < 2 ^ (B + 1)) →
  S.length * B < P.length → ∃ p, p ∈ P ∧ ∀ (x : Int), x ∈ S → w % ↑p ≠ x % ↑p
ModularWitness.enumeration_complete : ∀ (P : List Nat) (S W : List Int) (B : Nat), List.Pairwise Nat.Coprime P →
  (∀ (p : Nat), p ∈ P → 2 ≤ p) → (∀ (w : Int), w ∈ W → ∀ (x : Int), x ∈ S → (w - x).natAbs < 2 ^ (B + 1)) →
  S.length * B < P.length → (∀ (p : Nat), p ∈ P → ∀ (w : Int), w ∈ W → ∃ x, x ∈ S ∧ w % ↑p = x % ↑p) →
  ∀ (w : Int), w ∈ W → w ∈ S
SignedRadix.packed_zero : ∀ (b : Nat), 2 ≤ b → ∀ (D : List Int), (∀ (d : Int), d ∈ D → d.natAbs < b) →
  SignedRadix.pack b D = 0 → ∀ (d : Int), d ∈ D → d = 0
SignedRadix.pack_sub : ∀ (b : Nat) (A B : List Int), A.length = B.length →
  SignedRadix.pack b (List.zipWith (fun x1 x2 => x1 - x2) A B) = SignedRadix.pack b A - SignedRadix.pack b B
SignedRadix.pack_add : ∀ (b : Nat) (A B : List Int), A.length = B.length →
  SignedRadix.pack b (List.zipWith (fun x1 x2 => x1 + x2) A B) = SignedRadix.pack b A + SignedRadix.pack b B
SignedRadix.lift_bound : ∀ (q h w : Nat), 0 < q → w < h * q → w / q < h
SignedRadix.lift_injective : ∀ (q u v : Nat), u / q = v / q → u % q = v % q → u = v
SignedRadix.cycle_edge_gate : ∀ (a b c l₁ l₂ r₁ r₂ : Nat), l₁ + l₂ + a = 1 → a + b = 1 → b + c = 1 → c + r₁ + r₂ = 1 →
  b = 0 ∧ l₁ + l₂ = 0 ∧ r₁ + r₂ = 0 ∨ b = 1 ∧ l₁ + l₂ = 1 ∧ r₁ + r₂ = 1
SignedRadix.cycle_vertex_gate : ∀ (v l r : Nat), v + l = 1 → v + r = 1 → l + r = 0 ∨ l + r = 2
```

Source-level statements of the rest:

```
coprime_product (p : Nat) (L : List Nat) (h : ∀ x ∈ L, p.Coprime x) : p.Coprime L.prod
product_dvd (L : List Nat) (d : Nat) (hc : L.Pairwise Nat.Coprime) (hd : ∀ x ∈ L, x ∣ d) : L.prod ∣ d
pow_length_le_product (L : List Nat) (h : ∀ x ∈ L, 2 ≤ x) : 2 ^ L.length ≤ L.prod
filter_or_bound (P : List α) (f g : α → Bool) : (P.filter (fun p => f p || g p)).length ≤ (P.filter f).length + (P.filter g).length
congruent_iff_divides (p : Nat) (w t : Int) : w % (p : Int) = t % (p : Int) ↔ p ∣ (w-t).natAbs
any_exact_implies_modular (weights : List Int) (t : Int) (p : Nat) (h : t ∈ weights) : ∃ w ∈ weights, w % (p:Int) = t % (p:Int)
```

`collision p d := decide (p ∣ d)` and `covers D p := D.any (collision p ·)`.

## 2. Fresh build from clean state (task 2)

- **Toolchain.** `lean/lean-toolchain` = `leanprover/lean4:v4.35.0`. The binary is `~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean`, reporting `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`.
- **Dependencies.** Both files `import Std` only, and Std ships with the toolchain. They are not part of any `lean_lib` in `lean/lakefile.lean`, and they do not use Mathlib. No Lake or Mathlib build was needed and none was performed. The worktree has no `lean/.lake`.
- **Stale products.** Before each build, `find <worktree> -name 'ModularWitness.*olean' -o -name 'ModularWitness.ilean' -o -name 'SignedRadix.*olean' -o -name 'SignedRadix.ilean'` returned nothing. Each build wrote into a fresh, empty output directory.

The commands, run from the worktree root with `unset LEAN_PATH`. Here `TC` is the toolchain directory, `D` the dossier, and `OUT` an empty scratch directory.

```
$TC/bin/lean --root=$D -o $OUT/ModularWitness.olean -i $OUT/ModularWitness.ilean $D/ModularWitness.lean
$TC/bin/lean --root=$D -o $OUT/SignedRadix.olean    -i $OUT/SignedRadix.ilean    $D/SignedRadix.lean
```

| Run | Toolchain | ModularWitness | SignedRadix |
|---|---|---|---|
| 1 (first fresh build) | v4.35.0 (pin) | exit 0, 0.85 s, 0 warnings, 0 errors | exit 0, 0.62 s, 0 warnings, 0 errors |
| 2 (final re-run, new empty dir) | v4.35.0 (pin) | exit 0, 2.80 s, 0 warnings, 0 errors | exit 0, 0.42 s, 0 warnings, 0 errors |
| cross-check | v4.36.0-rc2 (commit b35cb10cf2ce…) | exit 0, 0 warnings, 0 errors | exit 0, 0 warnings, 0 errors |

Neither file produced a "declaration uses 'sorry'" warning in any run. Lean 4.36.0 final, the version the README names, is not installed on nibbles. Nothing was installed (brief: no installs). Free space on `/` was 208–210 GB throughout, above the 100 GB floor.

## 3. sorry / admit / native_decide / axiom (task 3): count = 0

```
grep -nE '\b(sorry|admit|native_decide|axiom|sorryAx)\b' ModularWitness.lean SignedRadix.lean
  → exit 1 (no match)
grep -nE 'implemented_by|@\[extern|\bunsafe\b|\bopaque\b|\bpartial\b|ofReduceBool|ofReduceNat|skipKernelTC|#exit|\belab\b|\bmacro\b|run_cmd|run_tac|set_option|trustCompiler|debug\.' ModularWitness.lean SignedRadix.lean
  → exit 1 (no match)
```

A case-insensitive search for `sorry` and `admit`, including in comments, also found nothing. The builds printed no warnings. The audit (§4) found `axiom-declarations=[]` in both modules.

## 4. Axioms (task 4): standard only

**In-file `#print axioms`.** These lines are printed during the build and were identical in runs 1 and 2:

```
'ModularWitness.unknown_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWitness.enumeration_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWitness.product_dvd' depends on axioms: [propext, Quot.sound]
'ModularWitness.collision_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWitness.fresh_modulus' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWitness.new_value' depends on axioms: [propext]
'SignedRadix.cycle_edge_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'SignedRadix.cycle_vertex_gate' depends on axioms: [propext, Quot.sound]
'SignedRadix.lift_bound' depends on axioms: [propext]
'SignedRadix.lift_injective' depends on axioms: [propext]
'SignedRadix.pack_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'SignedRadix.packed_zero' depends on axioms: [propext, Quot.sound]
'SignedRadix.pack_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Verifier audit.** The audit file `Audit309.lean` lives in the scratchpad and is not part of the dossier. It imports the compiled modules, enumerates every constant of each module with `Lean.collectAxioms`, and runs `#print axioms` on all 19 theorems. It was run as `LEAN_PATH=$OUT lean Audit309.lean` and exited 0 on runs 1 and 2, with byte-identical logs. It also exited 0 on v4.36.0-rc2, with identical `#print axioms` lines. Its full `#print axioms` output for the 19 theorems:

```
'ModularWitness.coprime_product' depends on axioms: [propext, Quot.sound]
'ModularWitness.product_dvd' depends on axioms: [propext, Quot.sound]
'ModularWitness.pow_length_le_product' depends on axioms: [propext]
'ModularWitness.collision_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWitness.filter_or_bound' depends on axioms: [propext, Quot.sound]
'ModularWitness.covered_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWitness.fresh_modulus' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWitness.congruent_iff_divides' depends on axioms: [propext]
'ModularWitness.new_value' depends on axioms: [propext]
'ModularWitness.any_exact_implies_modular' does not depend on any axioms
'ModularWitness.unknown_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWitness.enumeration_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'SignedRadix.packed_zero' depends on axioms: [propext, Quot.sound]
'SignedRadix.pack_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'SignedRadix.pack_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'SignedRadix.lift_bound' depends on axioms: [propext]
'SignedRadix.lift_injective' depends on axioms: [propext]
'SignedRadix.cycle_edge_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'SignedRadix.cycle_vertex_gate' depends on axioms: [propext, Quot.sound]
```

Whole-module `collectAxioms` summary (v4.35.0):

```
[ModularWitness] SUMMARY constants=23 theorems=21 defs=2 other=0 axiom-declarations=[] non-standard-axiom-uses=[]
[SignedRadix]    SUMMARY constants=26 theorems=20 defs=6 other=0 axiom-declarations=[] non-standard-axiom-uses=[]
```

Under v4.36.0-rc2, SignedRadix has 22 constants (17 theorems, 5 defs), because the compiler generates different auxiliary equation lemmas. The summary is otherwise identical: no axiom declarations and no non-standard axiom uses.

<details><summary>Per-constant audit listing (v4.35.0, verbatim)</summary>

```
[ModularWitness] theorem ModularWitness.covered_bound._proof_1_2 : axioms [propext, Quot.sound]
[ModularWitness] theorem ModularWitness.congruent_iff_divides : axioms [propext]
[ModularWitness] theorem ModularWitness.coprime_product : axioms [propext, Quot.sound]
[ModularWitness] theorem ModularWitness.product_dvd : axioms [propext, Quot.sound]
[ModularWitness] theorem ModularWitness.collision.eq_1 : axioms [propext]
[ModularWitness] theorem ModularWitness.covered_bound : axioms [propext, Classical.choice, Quot.sound]
[ModularWitness] theorem ModularWitness.new_value : axioms [propext]
[ModularWitness] theorem ModularWitness.unknown_separation : axioms [propext, Classical.choice, Quot.sound]
[ModularWitness] theorem ModularWitness.any_exact_implies_modular : axioms []
[ModularWitness] theorem ModularWitness.fresh_modulus : axioms [propext, Classical.choice, Quot.sound]
[ModularWitness] def ModularWitness.collision : axioms [propext]
[ModularWitness] theorem ModularWitness.filter_or_bound : axioms [propext, Quot.sound]
[ModularWitness] theorem ModularWitness.collision_count._proof_1_2 : axioms [propext, Quot.sound]
[ModularWitness] theorem ModularWitness.covers.eq_1 : axioms [propext]
[ModularWitness] theorem ModularWitness.pow_length_le_product : axioms [propext]
[ModularWitness] theorem ModularWitness.collision_count : axioms [propext, Classical.choice, Quot.sound]
[ModularWitness] theorem ModularWitness.unknown_separation._proof_1_1 : axioms [propext, Quot.sound]
[ModularWitness] theorem ModularWitness.filter_or_bound._proof_1_2 : axioms [propext, Quot.sound]
[ModularWitness] theorem ModularWitness.filter_or_bound._proof_1_3 : axioms [propext, Quot.sound]
[ModularWitness] def ModularWitness.covers : axioms [propext]
[ModularWitness] theorem ModularWitness.fresh_modulus._proof_1_1 : axioms [propext, Quot.sound]
[ModularWitness] theorem ModularWitness.enumeration_complete : axioms [propext, Classical.choice, Quot.sound]
[ModularWitness] theorem ModularWitness.filter_or_bound._proof_1_1 : axioms [propext, Quot.sound]
[SignedRadix] theorem SignedRadix.cycle_vertex_gate : axioms [propext, Quot.sound]
[SignedRadix] theorem _private.SignedRadix.0.SignedRadix.pack.match_1.eq_1 : axioms []
[SignedRadix] theorem SignedRadix.packed_zero._proof_1_4 : axioms [propext, Quot.sound]
[SignedRadix] def SignedRadix.pack._unsafe_rec : axioms []
[SignedRadix] theorem SignedRadix.pack.eq_def : axioms []
[SignedRadix] def SignedRadix.pack._sunfold : axioms []
[SignedRadix] theorem SignedRadix.pack_sub : axioms [propext, Classical.choice, Quot.sound]
[SignedRadix] def SignedRadix.pack : axioms []
[SignedRadix] theorem SignedRadix.lift_bound : axioms [propext]
[SignedRadix] theorem SignedRadix.cycle_edge_gate : axioms [propext, Classical.choice, Quot.sound]
[SignedRadix] theorem SignedRadix.pack.eq_2 : axioms []
[SignedRadix] theorem SignedRadix.pack.eq_1 : axioms []
[SignedRadix] theorem SignedRadix.pack_add._proof_1_4 : axioms [propext, Quot.sound]
[SignedRadix] theorem _private.SignedRadix.0.SignedRadix.pack.match_1.eq_2 : axioms []
[SignedRadix] theorem SignedRadix.packed_zero : axioms [propext, Quot.sound]
[SignedRadix] theorem SignedRadix.pack_sub._proof_1_4 : axioms [propext, Quot.sound]
[SignedRadix] theorem SignedRadix.cycle_vertex_gate._proof_1_1 : axioms [propext, Quot.sound]
[SignedRadix] theorem SignedRadix.cycle_edge_gate._proof_1_1 : axioms [propext, Classical.choice, Quot.sound]
[SignedRadix] theorem SignedRadix.packed_zero._proof_1_7 : axioms [propext, Quot.sound]
[SignedRadix] theorem SignedRadix.packed_zero._proof_1_6 : axioms [propext, Quot.sound]
[SignedRadix] def SignedRadix.pack.match_1 : axioms []
[SignedRadix] def SignedRadix.pack._f : axioms []
[SignedRadix] def _private.SignedRadix.0.SignedRadix.pack.match_1.splitter : axioms []
[SignedRadix] theorem SignedRadix.packed_zero._proof_1_5 : axioms [propext, Quot.sound]
[SignedRadix] theorem SignedRadix.pack_add : axioms [propext, Classical.choice, Quot.sound]
[SignedRadix] theorem SignedRadix.lift_injective : axioms [propext]
```

`SignedRadix.pack._unsafe_rec` is compiler-generated code for the recursive `def pack`; the source has no `unsafe` keyword. The kernel forbids safe declarations from referring to unsafe ones, so no theorem can depend on it. It is not an axiom.

</details>

**Kernel replay.** Run with `PATH=$TC/bin:$PATH LEAN_PATH=$OUT $TC/bin/leanchecker <Module>`:

| Module | Exit | Output |
|---|---|---|
| ModularWitness | 0 | (none) |
| SignedRadix | 0 | (none) |
| NoSuchModule309 (negative control) | 1 | "Could not find any oleans for: NoSuchModule309" |

Each module passed in both runs. (Operational note: `leanchecker --help` is not a help flag. It launched a full-environment check, which this lane killed; it was this lane's own process.)

## 5. Statement fidelity (task 5)

1. **Faithful, and slightly more general.** The modular lemmas are proved for any list of pairwise-coprime moduli that are each ≥ 2. The README's distinct primes are a special case.
2. **The hypotheses are jointly satisfiable**, so nothing is vacuous. Kernel-checked instance: `enumeration_complete [2,3,5,7,11,13,17] [0,1,6] [0,1,6] 2`, with every hypothesis discharged `by decide`. An `unknown_separation` instance separates 6 from S = [0] using P = [2,3,5].
3. **The hypothesis `hl : S.length * B < P.length` is necessary.** Take P = [2,3], S = [0], W = [0,6], B = 2. All other hypotheses hold, `hl` fails, and the conclusion fails because 6 ∉ S. This is checked `by decide`.
4. **`packed_zero` needs its digit bound.** `pack 3 [3,-1] = 0` although the digits are not all zero (checked `by decide`). It also needs `2 ≤ b`.
5. **`any_exact_implies_modular` is trivial by design.** It is the one-line soundness of a NO answer (an exact match also matches modulo p). It is correct, but it carries no content beyond that remark.
6. **Injectivity on [-R,R]^d (README §3) is not a Lean statement in the dossier.** It follows from `pack_sub` and `packed_zero`. The verifier proved it as `pack_injective_on_box`, with axioms [propext, Classical.choice, Quot.sound]. That proof splits off R = 0 separately, because `packed_zero` requires b = 2R+1 ≥ 2.
7. **Not in Lean (paper only):**
   - the counting bound K_lift ≤ K_Γ h^d (Lean has only the per-coordinate `lift_bound` and `lift_injective`);
   - the cycle-gadget support equality (Lean has only the two local degree-equation case splits);
   - the necessity family;
   - **everything algorithmic**: termination within K+1 calls, the strictly increasing prime sequence, the KB+1 prime-index bound, enumeration completeness at the algorithm level, the prime-size bound O((KB+1)log(KB+2)), and all running times.
8. **The runtime is conditional on unverified Dec-2026 preprints.**
   - Goel, arXiv:2612.04427v1 (submitted 2 Dec 2026). Thm 1 gives PIT time 2^{2^{K(log s)^{3/4}}} under a permanent lower-bound hypothesis H(c).
   - Per the fetched reference list (a partial summary, not verified verbatim), H(c) comes from a Nov-2026 "VP≠VNP over every field" preprint, and the faster rate the README uses comes from a stronger bound in another Nov-2026 preprint.
   - None of this was checked here. The README and the paper both say so.
9. **Version claim.** README §6 says the files were "checked with Lean 4.36.0", but the repository pin is v4.35.0. They were verified here on v4.35.0 (the pin) and cross-checked on 4.36.0-rc2. 4.36.0 final was not available.
10. **Citation accuracy.**
    - The README calls EHTW (ESA 2025) "Theorem 9 … unconditional n^{O(ℓ)} algorithm". The fetched paper's Thm 9 is the structural statement: an edge set F with |F| ≤ 2(ℓ−1) that forces the ℓ-th smallest weight. The n^{O(ℓ)} algorithm follows from it. The paper states it that way.
    - The README attributes the cycle gadget to EHTW Lemma 16. Only a summary of Lemma 16 could be fetched, so that attribution was **not verified verbatim**. The paper therefore relies on its own self-contained proof of the gadget.
11. **Honesty of the dossier.** The README does not inflate. It says the composition is "not end-to-end Lean", that it is not a general subexponential algorithm, and that it makes no novelty claim. The FAIL verdict comes from the bar, not from misrepresentation.

**What would close the gap.** One option is a Lean statement of Algorithms 8 and 11 over an *abstract oracle* on a finite multiset W ⊆ ℤ: a function `ℕ → Option ℤ` returning an attained weight congruent to t mod p, or `none`. It would prove correctness, at most K+1 calls, and the KB+1 prime-index bound. That would put the headline combinatorial theorems in Lean. The graph oracle and the running time would remain explicitly conditional, external inputs.

## 6. Executable cross-check

`node replay.cjs` (Node v24.21.0) was run twice. Both runs exited 0 with empty stderr; the final run took 2.4 s. The output was identical both times:

```
{"cycleFixtures":80,"cycleSupports":305,"cycleMatchings":5824,"cycleSubsets":7793,"groupFixtures":24,"groupLifted":74,"groupResidues":67,"groupQueries":7322,"targetTests":720,"queryCalls":3313,"maxPrime":139,"maxTrials":24,"enumerationFixtures":52,"enumerated":321,"enumerationQueries":5041,"enumerationMaxPrime":7867,"vectorTargetTests":150,"vectorWeightChecks":753,"gapChecks":32751}
```

Every count stated in README §6 is reproduced. The script uses an exact modular dynamic program as the oracle, so it does not exercise Goel's PIT backend.

## 7. Paper (task 6)

| | |
|---|---|
| Source | `research/reports/output-sensitive-exact-matching/paper.tex`: 34,524 bytes, ASCII-only, standard packages (amsmath, amssymb, amsthm, alltt, booktabs, hyperref, geometry, lmodern, fontenc); sha256 `1a0b45ed5add05df242244fcfda64e72e293f0526f4d938159318e8abd5181c6` |
| PDF | `research/reports/output-sensitive-exact-matching/paper.pdf` |
| Pages | **11** (US Letter, 612 × 792 pt), PDF 1.4, tagged |
| Size | **953,751 bytes** |
| sha256 | **`0743d686b5057e1a3af72cfbd3a6fbdcdc8b9dedad02f7c582981b6ae815a678`** |
| Fonts | DejaVu Serif (Regular, Bold, Italic), DejaVu Math TeX Gyre, DejaVu Sans Mono; all embedded and subset, with Unicode maps |

**Contents of the paper:**

- Title, and the author line "Derek Blair".
- An abstract with an explicit **Scope** paragraph: conditional on Goel and the permanent lower-bound preprints; not a subexponential or polynomial algorithm for general binary weights; Lean covers only the number-theoretic core; algorithms, reductions and runtime are paper-only.
- The setting and assumptions, with the external inputs labelled "not verified here".
- The lemmas, each with its Lean names.
- Algorithm 8 / Theorem 9 / Corollary 10, and Algorithm 11 / Theorem 12.
- The vector, group and colour extensions, the cycle gadget, and the necessity family.
- A Lean verification section:
  - a correspondence table (Lean / paper only);
  - verbatim `fresh_modulus` and `enumeration_complete` statements;
  - the build commands and exit codes;
  - the axiom table and the kernel replay results;
  - the `replay.cjs` counts.
- Status and limitations.
- References: EHTW ESA 2025; Goel arXiv:2612.04427v1; Raz ECCC TR26-359.

The proofs follow the README and the Lean files. The paper adds three things beyond the README:

1. A concrete support-difference bound, the bit length of n·max|w(e)|.
2. R ≥ 1 in the packing statement, with the example R = 1 + (n/2)·max|ℓ(e)_i| + max|τ_i|.
3. The corrections noted in §5, items 9 and 10.

**PDF route (no TeX).** This search found no TeX on nibbles:

- no texlive dpkg packages;
- no `pdflatex`, `xelatex`, `lualatex`, `latexmk` or `tex` in `/usr/bin`;
- no TinyTeX;
- no `/usr/local/texlive` or `/usr/share/texlive`;
- no snap.

Installing TeX is not allowed (no installs). The PDF was therefore produced in three steps:

1. `node tex2html.cjs paper.tex paper.html` converts the file. This verifier-side converter accepts only the LaTeX subset `paper.tex` uses, and **throws on any unknown macro, environment, package or unresolved `\ref`/`\cite`**, so no content can be dropped silently. It handles theorem numbering, `\label`/`\ref`/`\eqref`/`\cite`, equations, tables, alltt and the bibliography, and turns math into MathML. Its stats line: 10 sections, 4 subsections, 20 numbered statements, 11 proofs, 10 displays and 1 numbered equation, 383 inline formulas, 61 references, 20 citations, 29 labels, 3 bibitems.
2. Google Chrome 159.0.8154.58 headless prints it:

   ```
   google-chrome --headless=new --disable-gpu --no-first-run --no-default-browser-check --disable-extensions \
     --disable-background-networking --disable-component-update --disable-sync --user-data-dir=<scratch profile> \
     --no-pdf-header-footer --print-to-pdf=paper.pdf file://<scratch>/paper.html
   ```

   Chrome exited 0. It used a throwaway profile in the scratchpad and did not touch the user's browser.
3. Checks on the result:
   - `pdfinfo`: 11 pages, Letter.
   - `pdffonts`: all fonts embedded.
   - `gs -sDEVICE=nullpage`: parses without error, exit 0.
   - `pdftotext`: no U+FFFD or tofu, all section heads present, and the quoted Lean lines match the source verbatim.
   - **All 11 pages were rasterized** (`pdftoppm`, 80 dpi, plus 150 dpi for pages 7 and 9) **and inspected visually**: math, tables, code blocks, numbering, references and page numbers are all correct.

Typography differs from real LaTeX: DejaVu fonts, browser line breaking, and no TeX kerning. Before merge, or when TeX is available, `latexmk -pdf paper.tex` should be run to regenerate the PDF from the same source. **`paper.tex` has not been compiled by a TeX engine**, although it uses only standard macros and packages.

## 8. Files changed (all uncommitted; nothing committed, pushed, opened or commented)

| File | Change |
|---|---|
| `research/reports/output-sensitive-exact-matching/paper.tex` | new (this lane) |
| `research/reports/output-sensitive-exact-matching/paper.pdf` | new (this lane) |
| `research/reports/output-sensitive-exact-matching/VERIFY-309.md` | new (this lane) |
| `BRIEF.md`, `launch-claude-lane.sh` (worktree root) | pre-existing untracked files; not created or modified by this lane |

No tracked file was modified: `git diff HEAD` is empty. The dossier hashes are unchanged:

```
91dbfe2b496a1914823e412f134009e3f1818efb9eb1141a6703a4ce4a3105f6  README.md
f002c8b3af8cc581861852357dbe939a961dd0f000e9462e11017e1278f5576c  ModularWitness.lean (157 lines)
331cb8c7abc6a39da547b4de091ee294efb73c0ac5bfc972026b9fad7e808516  SignedRadix.lean (103 lines)
2460dbe43f3d719805f41bc9e15469560e2b0d152dd5e59dd60b8c73e4c434ba  replay.cjs
```

**Verifier-side artifacts** are in the scratchpad, which is not durable and may be cleared on reboot. Directory `/tmp/claude-1000/s/634473437152/scratchpad/`:

| Path | Contents | sha256 |
|---|---|---|
| `/tmp/claude-1000/s/634473437152/scratchpad/final-verify.sh` | re-run script | `394b619b…` |
| `/tmp/claude-1000/s/634473437152/scratchpad/final-verify.log` | its log | |
| `/tmp/claude-1000/s/634473437152/scratchpad/audit/Audit309.lean` | audit file | `59aad02e60cbe7a593c1acecc05108267cea3dda7b67ab49a9efb842f4e5b9be` |
| `/tmp/claude-1000/s/634473437152/scratchpad/audit/audit-v4.35.0.log` | audit log, run 1 | |
| `/tmp/claude-1000/s/634473437152/scratchpad/audit/audit-final.log` | audit log, run 2 | |
| `/tmp/claude-1000/s/634473437152/scratchpad/audit/audit-v4.36.0-rc2.log` | audit log, rc2 | |
| `/tmp/claude-1000/s/634473437152/scratchpad/build-v4.35.0/` | run 1 build outputs | |
| `/tmp/claude-1000/s/634473437152/scratchpad/build-final/` | run 2 build outputs | |
| `/tmp/claude-1000/s/634473437152/scratchpad/build-v4.36.0-rc2/` | rc2 build outputs | |
| `/tmp/claude-1000/s/634473437152/scratchpad/render/tex2html.cjs` | converter | `195b23e46425f2d8fe1e84404478b7262aa36485baab5f782650a5075fdf1891` |
| `/tmp/claude-1000/s/634473437152/scratchpad/render/paper.css` | print stylesheet | `636c32489e64cf394f26bd4b72704df61f89fc012c0606d1489973509b62875f` |
| `/tmp/claude-1000/s/634473437152/scratchpad/render/paper.html` | intermediate HTML | |
| `/tmp/claude-1000/s/634473437152/scratchpad/png/` | page renders | |
