# Adaptive and randomized arithmetic time–space lower bounds

**Written extension.** The [formal arithmetic register lower
bound](OBLIVIOUS-ARITHMETIC-REGISTERS.md) also applies to
adaptive exact numeric computation, on nonnegative integer
inputs of unrestricted magnitude, by a read-only arithmetic
machine with arbitrary comparisons and bounded error.
In particular any such weighted triangle counting algorithm
with worst-case time T and workspace W arithmetic words
satisfies T(W+1)^3=Ω(n³), even with input-dependent branches
and read addresses. The same bound holds for uniform per-input
expected time if the workspace is bounded on every run.
No Boolean or bit-RAM lower bound, Lean verification,
independent review or priority claim.

## Model and finite traces

An instruction can perform a bounded number of field operations
+,−,×,÷, comparisons with a fixed number of outcomes, or probes
of read-only scalar inputs. Work registers may be reused and
probed through addresses. Charge every operation and probe.
Count all simultaneously live arithmetic state in W, including
data registers used for addresses. Numeric input values arrive
as atomic field elements. Do not allow floor, bit extraction,
a table lookup that returns a field value from an unbounded
outside table, writing to the input, or an uncharged writable
output array. Program literals and input-independent random
constants are allowed. Outputs are exact field values, not
approximate answers.

For fixed n and fixed random tape, a trace fixes the control
outcomes, all input probe indices, and the identities and
aliases of work words accessed. Work addresses may be
canonically renamed by order of first use. With time cutoff T
there are at most L=(C(p+T+1))^(CT) distinct traces, for an
absolute model constant C and p=O(n^h) raw inputs for fixed
hyperclique scope parameters. Equivalently, it suffices to
assume any fixed finite bound L uniform in the random tape.
Input accesses admit at most p choices and each work
probe sees one of O(T) names or a first use. Other outcomes
are from a bounded set. Input-dependent indirect probes into
the read-only input and work array thus do not invalidate
finite tracing. We do not count infinitely many possible
arithmetic values as alternative trace outcomes. If an inner
primitive could branch into arbitrarily many data-dependent
numeric constants at unit cost, this trace argument would
not apply to it.

An execution trace that occurs on at least one well-defined
input induces a fixed straight-line register program with
length O(T), the same maximum live workspace up to a
constant factor, and output a rational function R=N/D.
Every executed divisor is generically nonzero: otherwise it
would be zero on the valid input following that trace. Overwrites
and dead words may be statically allocated without increasing
peak liveness on the trace. Branch hints from the trace inform
the fixed program only which instructions to execute; they
provide no numeric values from the input.

## A whole grid forces a formal computation

Let P be the requested hyperclique polynomial of degree r.
The trace numerator and denominator have total degrees at
most 2^(CT), obtained by writing a fraction at each step and
double-bounding degrees under each field operation. If R≠P
as rational functions, then N−PD is a nonzero polynomial of
degree at most d=2^(CT)+r. On the grid {0,…,B−1}^p it vanishes
on at most a fraction d/B, by the elementary polynomial grid
zero bound (induct on variables, using the leading coefficient
in the last variable and the univariate root bound). A rational
trace can succeed only at such a zero; requiring denominators
to be defined can only reduce its success set.

For each fixed tape, unless some valid trace computes P
formally, its entire success fraction on this grid is at most
Ld/B by a union bound. Choose B>4Ld. This bound is uniform
in the tape, whether the tape used bits or sampled scalar
constants. If success is at least 2/3 per input, averaging
over the finite grid implies a fixed tape with success
fraction greater than 1/4, so at least one valid trace
computes P formally. Apply the previous theorem to that
trace. For expected time uniformly at most T, truncate at
6T and count timeout as failure; Markov gives success still
at least 1/2, enough for the same argument. Both proofs
require the fixed workspace bound W on every run.

This applies equally to weighted symmetric undirected inputs.
Embed the partite input as a symmetric graph on kn vertices,
with weights zero on forbidden repeated-color h-edges.
A probe then returns either public zero or one raw
partite input entry. Each partite k-clique is counted once
in the unordered convention, or k! times in the ordered
convention, over characteristic zero. In particular the
triangle theorem is for actual nonnegative weighted numeric
triangles, not just symbolic correctness by assumption.

The grid size needed by the proof can be enormous. No
statement is made for only Boolean weights or for running
time measured in their bit lengths. The lower bound also
does not apply to decision-only triangle detection, which
does not return the polynomial. Finite comparisons and
branch outcomes are used only to reduce a successful numeric
algorithm to a rational trace, an established viewpoint in
[algebraic computation trees](https://www.ibr.cs.tu-bs.de/courses/ws2526/ag/material/papers/Ch3/BenOr.pdf)
and [BSS machines](https://math-inf.uni-greifswald.de/storages/uni-greifswald/fakultaet/mnf/mathinf/gassner/AbstractsGreifswald2010.pdf#page=121).
The new application requires the separate single-output,
register-width argument in the previous proof.

The grid zero condition was replayed in 420,500 exact finite
evaluations of 500 nonzero degree-1 through degree-7
polynomials over F_29. This illustration is not a formal
verification or the source of the asymptotic result.
```js
let checks=0, seed=12747;
const r=(m)=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>12)%m;};
const p=29;
for(let f=0;f<500;f++){
 const deg=1+r(7), a=Array.from({length:deg+1},(_,i)=>Array.from({length:deg+1-i},()=>r(p)));
 a[deg][0]=1+r(p-1);
 let zeros=0;
 for(let x=0;x<p;x++)for(let y=0;y<p;y++){
   let xp=1,sum=0;
   for(let i=0;i<=deg;i++){let yp=1;for(const c of a[i]){sum=(sum+c*xp*yp)%p;yp=yp*y%p;}xp=xp*x%p;}
   if(sum===0)zeros++; checks++;
 }
 if(zeros>deg*p)throw Error('grid zero bound');
}
console.log({checks});
```
