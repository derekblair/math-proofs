# Whole residual recensus and overlap resolution near dimension 34

This adds **32,085** disjoint labels. The dimension-34 lower count reaches **118,029,753 of 118,030,185**; at most **432** are still uncertified. The complete dimension-34 case and its Lean formalization are not claimed.

The same three independent balanced-pool construction works on earlier partially covered shapes when applied to the **entire** original residual label set before later shape-specific transfers. We enumerate that full set again, after removing only the exact original masks. If it is all covered under the new construction, the entire current remainder is covered, regardless of how previous partial positive labels overlapped new choices. We credit only the smaller published remainder, never the raw count twice.

- Three singleton chunks close all remaining labels in 108 previously considered shapes, adding 30,852.
- Two singleton chunks and a two-position chunk close three disjoint further shapes, adding 153. Each position is used in one mixed group only, and the target coarse shape is independently checked.
- One shape has 2,520 original residual labels. Replaying the previously counted orthogonal plans marks 1,422; the whole new test marks 2,502. The latter contains every orthogonal label (verified by direct per-label intersection), so the union adds 1,080 and leaves 18 on that shape.

The optimized transport-verification code and independent literal bounded-allocation code agree on all counts. The reduced witness lists retain only plans required by accepted labels except for the three compact two-position-chunk cases, which retain their complete pilot input. All proposed plans are independently checked for physical coordinate capacity and membership of the coarse size shape in the pinned 2,530-shape closure. Run `bash REPLAY.sh` for source manifest, cold prefix replay, and ledger. This is a lower count, not a full proof or a complete search over possible plans.
