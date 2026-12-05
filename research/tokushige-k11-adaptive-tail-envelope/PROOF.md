# Smaller exact tail proof by an adaptive envelope

This is a second proof of the suffix step for the final nine profiles of the dimension-34 case, not a new dimension or a Lean certificate. It replaces the 5,526,360 fixed bank-product choices per rank by a small exact backward dynamic program on two accumulated color counts. The allowed grid-phase pools and their first-three proof are unchanged.

For a rank i, let the terminal function be the indicator of a failing triple of total 34. Work backwards along the three row groups. If t coordinates have already been counted and the next row has size n, define
`G(a,b) = max over row laws L of sum_{x,y} L(x,y) F(a+x,b+y)`.
The first two counts determine the third because t is fixed at each stage. The row-law weights count assignments, not probabilities, and each bank law for a given row has the same total mass. For any particular later center, its row-law choices are among the computed banks. Backward induction shows its number of failures is at most the resulting `G(0,0)`: replacing a future fixed choice by a maximum taken after seeing the accumulated counts can only increase the bound. Thus it is sound that the dynamic program allows the adversary more adaptivity than the original problem permits.

Both programs evaluate every state on the relevant triangular count domains, using multinomial allocation or independent literal enumeration of the row laws. The same order (ordinary row, ordinary row, exceptional row) suffices at every rank. Its nineteen bounds total **42,457,339,314**, strictly below the constant pool mass **46,438,023,168**, leaving slack **3,980,683,854**. All other ordering results are also given in the replay table; they are not needed for the proof. The operation counts and bank domains are much smaller than in the previous full product calculation, which makes this a more practical target for later program verification.

Run `bash REPLAY.sh` with a C++17 compiler. The analytic bound is exact and independently replayed, but no Lean verification of the bank construction or dynamic program is claimed.
