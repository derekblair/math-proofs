# Minimum width-three obstruction to adjacent maximizers

For a finite poset with a strict, transitive majority order, orient each pair by
that order and let its minority count be the number of linear extensions that
reverse it. Write "adjacent" for consecutive elements of the majority order.

**Result.** Ten is the minimum size of a width-three poset in which no adjacent
pair achieves the global maximum minority count. This does not disprove either
the (1/3)–(2/3) conjecture or its consecutive-pair threshold strengthening:
the best adjacent pair in the witness already clears (1/3).

## Exact witness

On labels 0 to 9, let the strict predecessor masks be
`[16,0,17,23,0,16,2,95,223,114]`, with bit zero representing label zero.
The strict majority order is `[4,1,0,5,2,6,3,7,9,8]`. There are 347 linear
extensions. The adjacent maximum is 171, as seen in the
list `[113,124,91,171,166,81,0,149,106]`. The unique global maximum is
172 at (5,6), with 2 between them in the majority order. The three chains
`[4,0,2,3,7,8]`, `[1,6,9]`, `[5]` cover the poset, and
`{5,2,6}` is an antichain.

`BalanceMajorityWidthThree.lean` checks the strict partial order, exact width,
extension count, strict majority on every ordered pair, all adjacent counts,
and the unique global maximizer via kernel `decide`. The kernel checks use no
`sorry`, `native_decide`, or trusted external census. Independent JS replay
counts literal linear extensions with BigInt and checks two more witnesses.

## Exhaustive minimality through nine vertices

Every poset admits a natural labelling, with relations increasing in label.
Appending a new highest label is precisely the operation of choosing its
predecessor set as an ideal of the current poset. Keep width at most three:
an update creates a four-point antichain exactly when it leaves an old
three-point antichain disjoint from that ideal. The uncensored C++ replay visits
every such natural labelling, including repeats up to isomorphism. Thus it does
not depend on canonical-labelling or deduplication claims.

The JS verification separately keeps just those presentations with no decrease
in predecessor-mask value across adjacent incomparable labels, or just those
with no increase under `--max-labels`. For every isomorphism class the
lexicographically least mask sequence satisfies the increasing rule: swapping
adjacent incomparable labels preserves the natural labelling, neither exchanged
row contains either exchanged bit, and all earlier rows are unchanged.
Consequently a decrease would contradict minimality. The greatest sequence
gives the reverse rule. These rules survive truncating a suffix, so pruning
during growth preserves a representative all the way to the terminal depth.
Neither rule is claimed to give a unique labelling.

Both exact counters use predecessor-ideal DP. For a transition appending v to
an ideal S, prefix and suffix extension counts multiply to give the number
of full extensions crossing that transition. Summing over transitions with
u already present counts every extension with u before v exactly once. JS uses
the complementary endpoint formulation (count v after u when appending u);
all integers are below 9! in both implementations. For a tie-free majority
tournament, JS checks the score sequence n−1,…,0, equivalent to repeatedly
removing a universal winner. C++ instead removes a source at every step.
Neither computation treats a majority cycle or a tie as a strict total order.

Run:
```sh
lake env lean BalanceMajorityWidthThree.lean
node majority-width-three-fixtures.js
node majority-width-three-census.js
node majority-width-three-census.js --max-labels
c++ -std=c++20 -O3 majority-width-three-unpruned.cpp -o /tmp/majority-width-three-unpruned
/tmp/majority-width-three-unpruned
```

At nine vertices, the two pruned runs independently retain 231,697 and
1,459,051 width-three natural presentations, respectively. The unpruned run visits 11,106,683 width-at-most-three presentations at nine
vertices, 9,064,358 of which are width three with strict total majority. None
of the three runs finds an obstruction through size nine. The lower bound from this census is computational and is not
formalized in Lean. Related context: [Leighton and Moitra, On Entropy and Extensions of Posets](https://people.csail.mit.edu/moitra/docs/poset.pdf) and [On the 1/3–2/3 Conjecture](https://arxiv.org/abs/1706.04985).
