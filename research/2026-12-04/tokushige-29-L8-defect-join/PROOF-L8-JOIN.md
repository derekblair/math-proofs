# Length 29 with eight light margins: exact defect join on two real buckets

This is a generator and coverage proof, not yet a feasibility exclusion. Its pending literal terminal must return checked neutral blocks in the twenty real positions, or retain exact survivor records. No claim about other light counts, a cutoff change, or Lean.

## Three remaining shapes

There are two heavy edges in the graph on five rows. If they touch, two rows are isolated and the pinned light-twins result already excludes the instance. Thus the remaining graphs have two disjoint heavy pairs AB and CD and one isolated all-light row E. Endpoint reversal on either heavy pair negates its ordered phase, fixing all light margins. Interchanging the heavy pairs allows a zero-heavy pair to be first whenever there is one. Hence the three remaining phase shapes, labeled 0,1,2, are (Z,Z),(Z,P),(P,P) for the ordered AB and CD pair margins Z=(11,9,9), P=(10,11,8); all other pair margins L=(9,10,10). This uses no unexplored profile feasibility assumption.

## The exact one-unit transfer identity

Normalize E to zero columnwise, and append one virtual all-zero column only for the counting identity. Slice on A−E=t. The two t=1,2 buckets each have ten real positions, untouched by the virtual column. In either of them A is a constant-offset copy of E, so the four-row projection E,B,C,D of an irreducible instance occurs in the complete prior length-10 four-row atlas after independent row translations. Use a common translation of B,C,D to normalize bucket 1 to its atlas representative; bucket 2 may take any of the 27 relative translations of any other atlas profile. Denote the unknown common translations of B,C,D from the pinned zero-row-sum gauge by b,c,d in F3. It is safe to quantify over these all: every real profile gives at least one such triple, and the terminal uses only actual real positions in the two buckets. The virtual column may now have values (b,c,d) on those rows; it stays in bucket 0.

For varying row R define h_t(v) as the value histogram of R relative to E in bucket t of the augmented profile, before lookup reindexing. All E–R pairs are augmented flat, so sum_t h_t(v)=10. If G is the augmented ordered A→R histogram, then G(v)=h_0(v)+h_1(v+1)+h_2(v+2). Let H(v)=h_2(v)-h_1(v+1). Subtract the two marginal equations to get H(v+2)-H(v)=G(v)-10. Both real buckets have length ten, so sum H=0, fixing the additive constant and making the cyclic system unique. For C/D, G is flat and H=0. For B in the pinned gauge, G is (12,9,9) if Z, or (11,11,8) if oriented P. The unique H is (-1,0,1) or (0,-1,1), respectively. Common translation of B by b just rotates H by b.

Translate all B,C,D values of bucket 2 by +1 **for lookup only**. Its new row-R histogram at v is h_2(v-1). Therefore C/D lookup histograms exactly match those of bucket 1; row B is modified by K(v-b) where K(v)=H(v-1) at phase b=0, namely K_Z=(1,-1,0), K_P=(1,0,-1). For each canonical first profile/shape, test the three possible b, querying an exact dictionary of second lookup histogram triples. All three rotations of K are distinct, so a fixed ordered pair of atlas record IDs determines at most one b in a shape.

## Necessary partial margins and no silent omission

Reconstruct all twenty real positions with A residue 1 in the first list and 2 in the second. Undo the second lookup shift by subtracting one from B,C,D. Compute all ten outgoing histograms of row difference in these twenty real positions, *excluding the virtual position*. A full original length29 profile extends them only if its prescribed original margin dominates every partial bin after the corresponding common translations. A target rotated by s is M[(v-s) mod 3] at residue v.

In edge order E→A,E→B,E→C,E→D,A→B,A→C,A→D,B→C,B→D,C→D, the shifts are (0,b,c,d,b,c,d,c-b,d-b,d-c). Prescribed margins are L except edge index 4 (shape AB) and index 9 (shape CD). All nine joint possibilities (c,d) are checked exactly. Factoring the test is safe: E/A/B constraints on C involve only c; likewise those on D involve only d; CD then tests d-c. Thus the generator retains exactly the index-join candidates with a nonempty nine-bit shift mask. These are necessary conditions for an actual profile, not sufficient realizability claims. An independent direct-loop mask test is performed on each emitted record. Any candidate with a neutral triple/six in its real union refutes irreducibility for every shift in its nonempty mask. If a real union survives a literal terminal, retain its full record; the hidden nine-column A=0 bucket can then be tested via exact residual margins, not treated as impossible by default.

## Portable generator

Source tokushige-29-L8-defect-join-generator.cc SHA d2417b961863ff75dd021bfe97422bef4979366c24570328666c7d203cf73531. Compile C++20; run with PROFILES.bin and output filename. PROFILES.bin is ten bytes per length-10 atlas profile, projected types 0..26 in ternary order B,C,D (least significant B), default exactly 42,382 profiles. Optional third positional argument is an expected profile count for tiny controls, not for actual exhaustive results.

Output is 12 bytes per record, explicitly little endian:
- bytes 0..3: first ID 27*i (canonical atlas record).
- bytes 4..7: second lookup ID 27*j+z, with z ternary row shifts in the +1 lookup gauge.
- byte 8: shape 0,1,2; byte 9: b in 0..2.
- bytes 10..11: nonzero uint16 matching shift mask, bit c+3*d for each admissible joint shift.

Type reconstruction agrees with the prior C++ terminal: for bucket index t=0,1 use packed type t+1+3*c3(PROFILES[10*i+j],z,3-t); first z=0. Generator ID iteration is deterministic, and every (first ID,shape,second ID) is emitted at most once, checked literally. Multiple atlas representations can still describe the same labeled union; no claim of graph-isomorphism deduplication. Output reports indexed lookup/join counts, mask counts by shape and a rolling record digest. The real atlas run and literal terminal were pending at this specification checkpoint.
