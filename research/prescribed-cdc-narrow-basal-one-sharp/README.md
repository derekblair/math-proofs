# One clean marker is sharp for a narrow first-full basal fork

Write (X,Y) for a rooted fork and i for a leaf of mark i. Let

    T=(((((2,0),3),((3,2),0)),1),1)
    Q=((T,4),4)
    F=(Q,5)

The actual rooted profiles have widths 36, 108 and 216, respectively, and
all are free of pure two-marker translation periods. T uses and is dirty
at all four of its marks, Q at all five. F uses all six, is dirty exactly at
marks 0,1,2,3,4 and has its sole mark-5 leaf clean. In particular its root
is first-full (both child branches have proper support). So a theorem
guaranteeing a clean singleton for every narrow K-free full basal fork
cannot be strengthened to guarantee two. This fixture is not a no-flow
tree quotient and does not assert anything about lower-profile dominance
by other witnesses or about the possibility of becoming fully dirty later.
The finite theorem in BasalSharp.lean is checked by ordinary kernel
elaboration; the separate Python tuple implementation verifies all widths
and dirty counts, without using a packed Lean bitmap.
