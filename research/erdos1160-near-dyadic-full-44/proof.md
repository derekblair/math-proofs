# Erdős #1160: finite index a=44 with the combined μ6 receiver

This row uses the mathematically unchanged a43 combined defect-six marking theorem at base order 2^38 instead of 2^37. The proof is the same for every b in that theorem: a fixed degree-64 chart (R,σ), |D|≤64, at most nine fixed Schur multiplier generator images in the kernel, and at most four J/I generator images. In the cyclic quotient branch the base is C of order 2^38. In the S3 quotient branch it is the Sylow 2-subgroup P of the normalizer of the order-three complement, also of order 2^38; no split over C⊲P is assumed. The combined source mark is
    M_d = 2^[54+13b+6(d−9)] + 2^[13b+7d−1], b=38.
The two μ6 source families remain disjoint. No new classification or formal Lean verification is claimed.

The same variable-z weighted eight receiver uses target order 2^46. The clean rank moves from 29 to 30: pinned good/(|GL(30)||GL(16)|) gives floor log₂ 6287. The old four and combined six share with factor two at rank 10. All three demands (old four, combined defect-four six, and combined defect-six eight) share with factor three at ranks 11..29; independently allocating the same target output at that rank to at least three times each respective upper guarantees enough targets for their sum. The eight-source bases at ranks 30..38 are paid absolutely. Thus the clean rank 30 is not used by the eight receiver.

For normal defect-four (t+y=2), the exact prior rank bounds s≤d(C)≤s+4 justify omitting only s=12..25 in the residual, inside the six receiver rank interval 10..29. For S3 defect-four, s−rr≤d(P)≤s+5 justifies only s−rr≥10 and s+5≤29. For combined defect-six (t+y=3), omit normal s≥11 and S3 s−rr≥11, with larger base ranks paid absolutely. The auxiliary unmarked σ count for the S3 transfer is omitted only when s−floor(s/2)≥11, at which point all corresponding projected marked ranks are handled by the receiver. All remaining bins retain the sealed a43 estimates. The split-C4 and unused cyclic target arguments are unchanged.

The receiver exact integer replay gives L=6074 bits with derived marks (11,19),(12,21), six residual 5761 bits, and combined μ6 residual 6139 bits. The highest combined μ6 exception is d=14; d=15 gives 6023 bits, and no d in 18..29 is unfunded. The cold receiver checked 46,020,945 guarded integer powers. The normal residual is 6096 bits (y=0,1,2,3 subtotals 5993,6038,6095,6092), with 164,867,149 guarded integer powers.

The final direct comparison is
    2 Z [(1<<6074)+(1<<6096)+(1<<5761)+(1<<6139)+S] < Y
for the independently computed integer S from the S3 residual. The S3 guarded terminal exited successfully with residual bit length 6197 and 213,454,892 nonnegative integer powers. The strict joint inequality passed directly; the conservative positive ratio is less than 10^-24. Thus g(3·2^44)<g(2^46). This is a finite indexed result and not an end-to-end Lean proof or a resolution of the full conjecture.

Replay receiver against the previously pinned uniform low source and a39 normal source, then AST-guarded normal and S3. Concatenate the two normal source pieces before checking the assembled digest if the transport is split.