# Slope two: large-image exact strip certificate

Let M be a finite abelian group, T an automorphism, and a_r = |(T^r-I)M|.
In the affine strip with left-to-right level steps 0, 1, 2 and matching
actions I, I, T b + v_e at the respective left levels e, a simple cycle of
length 16 or 32 exists for arbitrary offsets if

    9/a_1 < 1   and   6/a_1 + 1/a_2 < 1.

The verified same-shore level span is 7, so the result also holds in an
affine cyclic quotient of marked period N > 7.

The general [collision/union-bound proof](../slope-minus-two/README.md)
applies with literal slope 2. Its node word closes for every starting
fiber point because the endpoint Laurent lamp belongs to the known
integer relation lattice and the net exponent is zero. At each node
any same-exponent collision forces a checked strict child lattice
inclusion, adding the difference and four of its T-shifts. If none
occurs, the maximal profiles for the other collisions are nine gap-1
equations, or six gap-1 plus one gap-2 equation. Each normalized equation
is empty or one kernel coset of relative size 1/a_r. The strict union
bound excludes simultaneous coverage of all fiber points. All reachable
nodes are checked, so strict growth cannot continue indefinitely.
For slope 2 the smaller endpoint level is the left-shore level,
so the offset indexing agrees with the stated model.

In particular, if a_1 >= 10 and a_2 >= 3 the two inequalities hold.
In any remaining finite case either a_1 <= 9 or T^4=I: if the image of
U=T^2-I has size at most two, T preserves this image and acts there
trivially. Thus U^2=0 and 2U=0, giving (I+U)^2=I.
For odd fibers the same residual is smaller: image size at most two
forces U=0, so outside a_1 <= 9 only involutions remain. This is a
reduction of the slope-two case, not a proof of the residual cases.

Replay: `python3 check.py 2 chart.json` (Python 3, SymPy 1.14).
Exact integer HNF and reconstructed prefix checks cover all 1,324
nodes (1,062 length 16; 262 length 32). This is not an end-to-end Lean
verification or a resolution of the full Erdős–Gyárfás conjecture.
