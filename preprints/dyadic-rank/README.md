# Counting parallel paths on dyadic cuts

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean proof map](../../lean/docs/dyadic-rank.md) · [Verification](../../VERIFY-182.md)

**PARTIAL · Tranches 37–44 UNVERIFIED.** The last coordinator-confirmed build with standard axioms is tranche 36 at `4cd2936def4a`. The bakkie check at `486635b8fbb2` failed in `PanelVote.voteFee_mono` in `PanelEngine.lean`. The replacement proof and all later modules await a fresh build, axiom audit and kernel replay. The [LaTeX source](paper.tex) runs through Section 80. The checked-in PDF covers tranche 33 and awaits coordinator regeneration.

Sections 77–80 place the four quadrant answers, residuals, joins and their products in the same writable array as the reduced counts and grid. The signed queries now check a generated stack program, initialize the array from the directory size, perform the pass and read the final left factors. The matrix bound $Hnr+1+522nr$ includes the inverse. The count tape, coefficient bank, program, heap and other storage remain separate. For a plan with $s$ moves and cursor width $\ell$, the proposed check including instruction generation and fetch costs at most $(4\ell+8)s+2$. The projection rate per source row remains $\widetilde O(r^{9/5})$ under the stated sharing, indexing and word-cost assumptions. The full bit-time theorem remains open.

Sections 73–76 give word addresses to the rank-48 products, the projection grid and the retained left factors. The scratch area can start immediately after the answers. A pass over the directory reads the same count tape at each prime and writes each answer at the base of its count rectangle. The new stack check uses a carry comparison and charges $3\ell+5$ per frame. The proposed $9/5$ projection exponent per source row still assumes finite index maps as wiring, a supplied plan and polylogarithmic widths. Sections 77–80 extend the layout to the inverse and charge the emitted program.

Sections 69–72 audit the sharing required by the direct projection. The new schedule stores the coefficient bank, rank-48 mixtures, child answers, residuals and complete grid tiles. A residual and a join together use six of the seven reserved square calls. For $x$ source rows and $s$ selected rows the proposed stack uses at most $1+522xs$ temporary matrix words. The opening includes the adder columns for its cursor. Sections 73–76 connect this schedule to the grid and charge the cursor checks.

Sections 65–68 give a two-pass writer and a direct modular solve. The first pass sizes the count array. The second records the offsets and copies the counts with a carry test and two cursors. Each screened prime reads the array in place and computes $C_q G_q^{-1}$ with a cropped quadrant inverse and rank-48 products. The proposed projection rate per source row is $\widetilde O(r^{9/5})$ with shared products at polylogarithmic address widths. Section 72 extends this estimate to the scratch cursor.

Sections 61–64 keep the overlap counts and a signed determinant for each directed block. The new schedule places all count rectangles in one array and applies the adjugate once per screened output prime. Its projection charge per source row is quadratic in the rank bound up to logarithms. The older route computes a reusable integer table and still has a cubic row rate. Both routes leave the full bit-time theorem open.

Sections 47–48 give a $14/5$ dimension exponent per odd prime for one board divisor. Sections 49–52 combine the packed archive from the input lists with product formation, screening, signed recovery and normalization. Sections 53–56 add one opening per prime, signed row transfers, path construction, schoolbook contraction and all branches of the injection sieve. A three-role sieve pays for one three-path leaf, three two-path leaves and two one-path leaves, even when their residues cancel. The uniform projection still has a cubic rate per source row up to logarithmic factors.

Sections 57–60 split the inner axis into tiles. The local maximum strip length selects reconstruction or paired moments. The new schedule targets the exponent $j-\lfloor j/2\rfloor/5$ in the strip width for $j$ paths, including $14/5$ for three paths. At two, one auxiliary prime serves every tile side and every signed branch. The estimate includes arithmetic, logical operand transfers and the side controller. Physical storage, sharing, general control and the full bit-time theorem remain open.

The eight independent checks use the standard library, Python 3.10 or newer and assertions enabled. Run them from this directory. None runs Lean.

| Sections | Command | Coverage |
|---|---|---|
| 49–52 | `python3 -B check_archive.py` | Selection, integer archive, screening and normalization |
| 53–56 | `python3 -B check_measured.py` | Word transfers, opening and signed traversal |
| 57–60 | `python3 -B check_tiled.py` | Packed rank-48 tensor and blocked products |
| 61–64 | `python3 -B check_deferred.py` | Count directory, integer row replacement and modular elimination |
| 65–68 | `python3 -B check_direct.py` | Cursor bounds, padded inverses, rectangular projection, rates and signed streams |
| 69–72 | `python3 -B check_shared.py` | Full tensor recursion for every projection product, flat-buffer lifetimes, cursor arithmetic and signed queries |
| 73–76 | `python3 -B check_ram.py` | Word writes with arbitrary old contents, reused slots, persistent readback, checked frames and absolute address bounds |
| 77–80 | `python3 -B check_inverse.py` | Aliased and singular inverses, moves and visits, address widths and signed streams from retained answers |

**Scope through tranche 35.** The note proves the rational cut-rank bound for weighted path products, the balanced contraction for parallel paths, and a signed recurrence for injective bicliques. It also gives a fourth-trace identity and a reference inversion for simple cycles. Sections 7–9 cover pivot discovery, application of a stored hierarchy, Gram certificates, small primes, signed CRT, bit-column arithmetic and reverse accumulation of role profiles. Section 10 proves cycle normalization, binary Walsh evaluation and the series-parallel kernel width recurrence. Sections 11–13 derive the sparse basis and projection, multiply stored hierarchies, and recover signed parallel-path totals over a common set of primes. Sections 14–15 cover trie construction, modular word operations and the signed integer sieve with exact normalization. Sections 16–17 give an addressable array for the input, a signed field sieve and a mixed-radix reconstruction with explicit arithmetic charges. Sections 18–19 cover deterministic prime generation, screening, cached Gram matrices and reuse of packed integer projections. Section 20 screens all candidates with one product tree and one remainder tree and charges the exclusion product, given an assumed multiplication charge. Sections 21–23 prove the corrected sixth, seventh and eighth traces for six-, seven- and eight-cycles, with ten, twelve and thirty-five quotient shapes and their coefficients. Section 24 lays out the product and remainder trees as preorder arrays and charges their memory traffic, addresses and loop control, and does the same for the exclusion product. Section 25 multiplies integers by a recursive transform modulo Fermat numbers with an explicit count of full-adder cells, and forms the product tree and the exclusion product with it. Section 26 divides by Newton iteration on this multiplication and runs the remainder trees and the tree screen with implemented products and divisions. Section 27 charges the memory traffic, addresses, control steps and frame stack of both recursions and runs the trees and the screen with the framed recursions. Section 28 runs the leaf contraction on values that count their own ring operations, at the traversal price of the schedule and at the column price of the modular arithmetic. Section 29 charges the support probes of each plan as tallies on the integers at the column price of a count, with the trie lookups of the membership bits at one column per node of a read, prices the rest of the sparse plan in residue words, the eliminations of every merge and the tile products of the integer projection given the adjugates, proves that the words fed at the reconstruction characteristics are the residues of the integer numerator, reconstructs the stored integer table from them per entry by the mixed-radix signed CRT of Section 17 within a CRT price, charges the adjugates and the reconstruction once per factor, charges the plan and the shared reduction of the stored strips once per signed run and the words of each residue, the path construction and the traversal at the column price of a ring operation, and assembles the plan and a residue budget. Section 30 implements the determinant over a prime field on residue words by elimination and expansion along the first column, within three cubes of the word rate at the dimension cubed, searching the pivot in the order of the rows by zero tests of the adder at b columns per tested word. Section 31 implements the inverse by Gauss–Jordan elimination within four cubes, the rows and their pending columns in order by the same zero tests, builds the adjugates at the characteristics coprime to the determinant of the Gram matrix within nine cubes, and restricts the reconstruction lists to those characteristics at the word width of the plan. Section 32 reduces the stored integer projections to the words of every chosen prime once for the whole run, per stored entry by the cheaper of one remainder tree of Section 26 over the whole list, run by the framed recursions, and the direct reduction of the magnitude at every prime on words, which costs one cube of the word rate per prime and, with its traffic, addresses and control, two cubes and twice the address width plus two; it lays out the remainder-tree route the same way and makes the choice between the two routes by the laid bounds; it forms the words of each residue at one cube of the word rate per stored entry and bounds the signed run of at least two residues by their number times the abstract budget at the schoolbook exponent times the larger of two rates, the word rate of the plan and the residue cube rate, the remainder tree alone keeping a third rate, and bounds the run with the layout of both routes, and the run without the sharing with every residue reducing the stored entries directly, in the same way. Section 29 also charges the accesses of the mixed-radix reconstruction of the stored tables. Section 31 also computes adjugates by row replacement at every prime, including singular reductions, within $4d^5$ cubes including Gram reduction. Section 6 proves the readback and arithmetic charge at exponent three for one supplied rectangular multiply-add per split. Section 32 bounds a singleton run including setup at twice the plan rate and the same laid price. Section 33 gives a uniform adjugate on residue words at every prime within b + 22d³·perCube(b,k) adder columns. Sections 34 and 35 give a seven-product word grid down to exponent $\log_2 7$, selection on explicit candidate slots and a separate numerator reconstruction that allows singular Gram matrices. Section 36 gives the 48-product grid at exponent 14/5, weighted moment operands and a signed parallel-path traversal over the slot archive. Section 37 gives subcubic elimination under a recursive leading-block promise, a separate joint numerator and CRT budget and the arithmetic for selecting the controller width. Section 38 tests the leading-block promise, gives an exponent of 14/5 on accepted inputs and checks rank certificates before a general fallback. It generates the coefficients and auxiliary prime, counts controller lengths, stores uniform numerators and evaluates the injection sieve on slot archives. Section 39 gives unrestricted rank and generalized inversion on dyadic squares and computes the binary determinant and adjugate. Section 40 recovers original pivot indices on arbitrary rectangles, counts support tests and rank additions and computes binary determinants and adjugates at all orders. Section 41 computes odd-prime determinants and adjugates at all orders with a rank-48 arithmetic schedule. Section 42 proves rational row selection on indexed integer squares. Sections 43–45 store the winners, compute uniform feeds and recover signed counts. The current LaTeX source uses the Gram radius $L^s$ for $s$ winning rows, with $L=\max(1,n)$, in Sections 45–46. Section 46 computes the board divisors and forms the exclusion product before screening. The proposed bit times in Section 6 remain open in Lean.

The [main research packet](../../research/rational-parallel-path-homs/PROOF.md) concerns fixed patterns on simple graphs presented in a given order. For the three-path case the target is $\widetilde O(mr+nr^w)$, with $r$ bounding the rational sibling ranks and $w$ an available exact square multiplication exponent. The formal development separates the identity from the cost of obtaining and using the factors.

## Reproduction

For the tranche 33 edition, the two builds used Tectonic 0.17.0 with cached resources. Both outputs matched byte for byte. On nibbles the `qpdf` command is not installed; the two builds and the checked-in PDF passed `qpdf_check_pdf` from the installed libqpdf 11.9.0, the library behind `qpdf --check`, with no warnings, and a truncated copy was reported as damaged. For a new edition, compare both fresh renders before replacing the historical PDF. Only run the comparison against the checked-in PDF when reproducing its own source revision. From this directory, use a fresh absolute scratch directory `S` on a volume with at least 100 GiB available and put that Tectonic executable on `PATH`.

```bash
set -euo pipefail
src="$PWD/paper.tex"
exec 9< /tmp/math-lean-build.lock
flock -x 9
export SOURCE_DATE_EPOCH=1797292800
export FONTCONFIG_FILE="$S/fonts.conf"
printf '%s\n' '<fontconfig/>' > "$FONTCONFIG_FILE"
for run in runA runB; do
  test "$(df -B1 --output=avail "$S" | tail -1)" -ge 107374182400
  mkdir "$S/$run"
  cp "$src" "$S/$run/paper.tex"
  (cd "$S/$run" && tectonic --untrusted --only-cached --keep-logs paper.tex)
  qpdf --check "$S/$run/paper.pdf"
done
cmp "$S/runA/paper.pdf" "$S/runB/paper.pdf"
sha256sum paper.tex "$S/runA/paper.pdf"
```

| File | SHA-256 |
|---|---|
| [paper.tex](paper.tex) (tranche 44) | `a8c16ccb2715b4f073363c23e437a5cc100e2f538064e46d33374f81c780f0ce` |
| [paper.pdf](paper.pdf) (tranche 33) | `5765a959ff9ec97097f26bb4c90427e223c52f877820fe3337b7765aa0c1e8ac` |

## Citation

```bibtex
@misc{mathproofs2026dyadicrank,
  author = {{Math Proofs Project}},
  title = {Counting Parallel Paths on Dyadic Cuts: Rational Rank, Signed Weights and Injective Bicliques},
  year = {2026},
  note = {Verification note 182, partial formalization},
  url = {https://github.com/derekblair/math-proofs/pull/182}
}
```
