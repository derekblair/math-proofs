# Two-minimum insertion and an XYZ prefix-mass cap

December 8, 2026. A scoped written restriction relevant to the stem-one case of [Eriksson's width-three working paper](https://airr.science/papers/ARR-2026-4FQQYZNT938TNSXG/). This does not validate its case taxonomy, supply a balanced pair in general, or establish priority. The primary correlation input is L. A. Shepp, *The XYZ conjecture and the FKG inequality*, Annals of Probability 10 (1982), 824–827, [DOI](https://doi.org/10.1214/aop/1176993791).

## Exact insertion

Let P be a finite poset with exactly two minimal elements u,c and put R=P minus {u,c}. In a uniform linear extension L of R let U,W be the first 1-based rank of a successor of u,c respectively, or |R|+1 if absent. Every R vertex has at least one of these minima below it, so min(U,W)=1, including empty R. Inserting u and c in the gaps preceding their first successors yields UW+min(U,W)=U+W extensions of P: different gaps determine the order, equal gaps admit both orders. Precisely U of these put c before u, and one each begins u,c or c,u.

Let x=E U, y=E W and T=x+y, expectations under uniform R. Consequently e(P)=T e(R), Pr(c<u)=x/T, and both prefix probabilities equal 1/T. The induced R extension law has density (U+W)/T. For z in R with rank J, the number of preimages putting z before c is (W-J)_+, because such a gap forces u into gap zero. Thus Pr(z<c)=E[(W-J)_+]/T, and symmetrically Pr(z<u)=E[(U-J)_+]/T. The law for R-pairs is correspondingly tilted by U+W.

Partition R into D (above u only), C (above c only), and E (above both). D,C are disjoint downsets and incomparable across sets by transitivity. In width at most three, if D contains two incomparable vertices then C is a chain and D has width at most two. The excesses U-1 and W-1 are respectively initial C and D prefix lengths and their supports are disjoint.

## Scoped theorem

Assume D has exactly two minimal elements a,b, and the three comparisons c<u, a<c, b<c all have probability strictly below 1/3. Then

    2x < y,
    4y < 5x+9,
    x<3, y<6, T<9,
    Pr(u,c prefix)=Pr(c,u prefix)>1/9.

Proof: because every D vertex lies above one of a,b, the event c precedes both is the disjoint union of all c-first extensions and those beginning u,c. Indeed if u is first and c is not second, the next vertex must be in D, and it must be a or b. Thus the probability of A union B, where A={a<c}, B={b<c}, is (y-1)/T. The minority hypothesis c<u gives y>2x. The two other minority hypotheses and the dual XYZ inequality give

    Pr(A union B) <= Pr(A)+Pr(B)-Pr(A)Pr(B) < 5/9.

Therefore 9(y-1)<5(x+y), i.e. 4y<5x+9. Combining the inequalities gives the asserted bounds. In addition, without XYZ, Pr(A)+Pr(B)<2/3 gives y<2x+3 and the exact overlap budget

    Pr(A intersection B) < (2x-y+3)/(3T) < 1/T.

This proof uses no width assumption beyond any external use of the two-head hypotheses. It applies to the stated explicit hypotheses, not automatically to every width-three poset. The expected stopping times are bounded, not their maximum possible values. The equality-face case u below all of R has U=1; the proof also permits U>1. The full conjecture remains open.

## Review and literature context

The insertion identities were checked in exact finite controls; the cap received independent written review. This note makes no claim of Lean verification or independent rediscovery priority. The December 8 search found Shepp's established inequality and the recent unscreened working paper; the exact application here has not been exhaustively novelty-checked.
