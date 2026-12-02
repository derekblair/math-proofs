# Natural max-ten: four high-quota decagon ring modes excluded

For natural original max-ten, assume no 4/8/16/32-cycle and contract
all facial triangles. By the guard and quota-six packets, the core has
only degrees five through ten, a decagon X0 is unmarked, and its
ten-link has at least seven larger neighbors (sizes 7–10), with no H4.
It sees at most one P0 and at most seven X0; seven X0 cannot be consecutive.
Dependencies:
- guard bc3741d40f1048f1fa72d1adf19be8327d1d1c2c2abd777d372c6b07915b1136;
- q6 8e916ee778e19021c64e5c64f968afe8e6a714dbe87a8f9fa287dbeb37a6583d;
- ≤7 X0 3454457abc061d20915448f1397cedba5f8942785b97eb95207d9531b9235a9e;
- no seven consecutive cb7a7231e35b17fe53be1cd3c1b67dcee953802baa6e82cbbac4b427637915f8.
Here q counts all larger faces, not merely X0 contacts.

The remaining label alphabet is P0/P1/H0/B0/B3/O1/O2/N0/N1/X0.
Choose the first priority type present in the order
B3,O2,N1,O1,P1,P0,H0, with a separate category when none occur.
The last category is the already checked all-unmarked all-larger q10
mode. This packet rules out the B3,O2,P1,P0 priority branches.
Thus an avoiding X0 sees neither H4, B3 nor O2. If it has neither
N1 nor O1 contact, it is surrounded wholly by unmarked faces, has
no P0 neighbor, and must have one, two or three H0 neighbors.
Those remaining branches are not ruled out here. Neither full
natural max-ten nor broad Erdős–Gyárfás is asserted, nor Lean.

## Coverage

Replay the exact necessary three-seat X0 windows and the two-sided
P0/P1-centered five-window lists (q6 packet). Every true typed ring
has ≤3 smaller seats and at most one P0. It obeys these window lists
even across the cyclic seam, with both reflected five-windows allowed.
It also obeys the known X0 support cutoffs.

If B3 or O2 is the highest available priority, root the cyclic link
at one occurrence of that label. Exclude only higher priority labels
from other positions. The first two rim seats and X0 supply the first
actual dual facet. Continue recursively by appending each next seat,
and stop any type word that cannot meet the lower-count, X0-support or
already visible window necessities. At a full ring check wraparound
windows and last-to-first contact (a necessary overapproximation).
No complete list of full ring words is imposed in advance.

If P0 or P1 is the chosen priority, root around that face's necessary
five-window instead: it is in the center of the prescribed first five
slots, with the ten-ring wrapped to start two positions earlier.
Retain every admissible window up to reversal about the chosen face.
After that window all outside labels consistent with priority and the
same earlier necessary checks are allowed. These steps exhaust the
four priority categories even with multiple equal-priority faces.

In each step the next actual slot is distinct by the simple dual link
and shares the known two outward edges at their prescribed far corner.
Enumerate every optional old face contact, order and orient shared
edges, include all positive gaps and actual zero gaps, and all
compatible mark counts. In a cubic polyhedral map, sharing a primal
vertex entails sharing their unique common edge, so no additional
vertex identifications are possible. Reject a competing face at an
occupied aperture. For each finite patch search for an actual simple
cycle with any marked lift of length 4,8,16,32.

The last tests for B3 are 6,782/0 at depth5, for O2 1,249,873/0
at depth5, for P1 72,204/0 at depth6, for P0 501,828/0 at depth6.
The native C cycle predicate is a speed-only exact DFS: fix the least
vertex, allow no repeated vertices, retain one orientation and test
the interval [d+m,d+2m]. Stop extending only after checking a closure
with d+m≥32. Use 64-bit masks in the older kernel and unsigned 128-bit
masks for 64–127 vertices in the wide variant. Replay 4,500 old and
4,947 additional independent Python comparisons including seam cycles
and sizes up to127. Face-incidence enumeration remains Python.
