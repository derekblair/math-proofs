# A tensor-stable nonuniform moment bound under whole-prefix separation

Retain the same 27-point (19,23) seed S in Naslund [Hexagon:2610.00151v1, §6.3](https://hexagonmath.org/pdf/2610.00151v1). This note treats a different restriction from equal leaf widths. For each prefix, assume its full descendant set lies in a containing interval and that two child containing intervals are ordered and disjoint whenever their next letters form an edge in the depth-one relation. Lengths can be arbitrary nonuniform real numbers, depend on the entire prefix, and use a different schedule at each vertex. We call this **whole-prefix separation**. It is sufficient, but not necessary, for the actual prime-specific word relation: an outer edge changing only one coordinate may have only partial comparability between the two descendant fibers. This certificate does not constrain schedules that exploit that partial comparability, nor support thinning.

Let f equal the published (19,23) contribution 0.0681150585658841330427119 at alpha=0.7580758318008816. Write w_i for the (relative) lengths of any such 27 child intervals inside one parent interval. Every directed depth-one path P imposes Σ_{i in P}w_i≤1. Take the ten weighted paths in certificate.py, with positive integers λ_P summing to L. Define coverage c_i=Σ_{P containing i}λ_P/L. Every c_i>0, and averaging the path inequalities gives Σ_i c_i w_i≤1. Then Hölder's inequality gives
```
Σ_i w_i^f
 = Σ_i (c_i w_i)^f c_i^(−f)
 ≤ (Σ_i c_i w_i)^f (Σ_i c_i^(−f/(1−f)))^(1−f).
```
The finite rational checker proves Σ_i c_i^(−f/(1−f))<28.81 and 28.81^(1−f)<23<437^(2 alpha−1). Thus every one-step uneven schedule has moment <23. The weights are integer data and checked on explicitly listed paths; numerical discovery is not used by the verifier. Log comparisons use the atanh series with rational tail and positive exp uses rational Taylor upper bounds.

For any containing interval of length v, scale to length one; its children have sum of f-moments at most 23 v^f. Apply the inequality at every prefix to get f-moment at most 23^e on the depth-e low-word alphabet, for arbitrary allowed uneven schedules. Under Naslund's usual composite lift, all free odd digits replicate each low-word interval and multiply the f-moment by F=437^e. In this scope the threshold is therefore still impossible even at unbounded depth: the low moment would have to exceed (437^(2 alpha−1))^e. The claim is for replicate-by-low-word free digits, not arbitrary different widths on different odd-digit lifts. This is a tensor-stable barrier for full prefix-separated composition; it does not imply a width-independent bound for all interval alphabets on the same word set.

Provenance: independently audited one-step bound for the published seed, not a new exponent, and no Lean or historical priority claim. It has no bearing on the published construction's exchanged 729-point alphabet or independently assigned final widths.
