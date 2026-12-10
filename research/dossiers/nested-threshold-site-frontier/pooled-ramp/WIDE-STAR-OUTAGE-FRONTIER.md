# Wider local ramps attain the exact cardinality-based pair-topology frontier

**Result.** With four domains, exactly 130 occupied physical sites, at most two slots per site (from distinct domains), and rosters of at most 63 slots each, consider one uniform secret and perfect privacy against a whole domain plus any 63 physical sites. Outage of one domain removes its own slots; physical loss removes all slots there. For even f from 2 through 10, the exact least slot count for recovery after any one-domain loss and any (f) further physical losses is (127+9f/2), among schemes whose authorized sets depend only on the four observed slot counts. The construction also recovers after (3f/2) physical losses with no domain lost. At (f=8) this is **163 slots, 8/12 faults**, versus 172 slots and 8/10 faults for the earlier two-signal layout. The result is about rank and perfect sharing in the stated model, not a new encryption primitive, general secret-sharing lower bound, or active-envelope security proof for this topology.

## Lower bound without any assumption on local width or rank

Let (M) be total slots; (c_{ij}) is the number of sites shared by rosters (i,j); (n_i) is roster size. Each double site adds exactly one to (M-130), so (C = Σ c_{ij}=M-130). Fix (i,j). Delete one of the other domains and leave the fourth, (g), nominally full. Place (f) physical losses in the union of (i,j), first taking (min(c_{ij},f)) shared sites. If the union has fewer than (f) sites, deleting all of it would leave only (g), violating perfect privacy, so this choice is available. Let surviving counts in (i,j) be (a,b). Even if some losses also hit (g), the counts (a,b,n_g,0) recover by monotonicity.

An adversary with domain (g) can reproduce **counts** (a,b) by acquiring at most (max(a,b,a+b-c_{ij})) sites: include (min(a,b,c_{ij})) shared sites first and meet the residual quotas, discarding any excess slots. Since (a,b ≤ 63), privacy forces (a+b-c_{ij} ≥ 64). Substituting the exact number of deleted slots yields
```
n_i+n_j ≥ 64+f+c_{ij}+min(c_{ij},f).
```
For one of the three pairings of the four domains, the opposite overlaps (c,c') have sum (v ≥ C/3). Adding the two inequalities and using (min(c,f)+min(c',f) ≥ min(v,f)) gives (M ≥ 128+2f+v+min(v,f)). If (v ≤ f) this implies (M ≥ 124+6f), and if (v ≥ f) it implies (M ≥ 127+9f/2). The first bound is at least the second for (f ≥ 2). The privacy comparison needs count-defined authorized sets and the per-roster cap. It does not preclude better codes exploiting the exact location identities, triple colocations or larger rosters.

## Star construction

The center roster has (31+3f) slots; each leaf has (32+f/2). Each center–leaf overlap has (c=3f/2-1) sites; other overlaps are zero. The singleton counts are the roster counts minus their incident overlap counts. These are nonnegative, the local lengths are at most 63 on this range, and the number of physical sites is exactly 130.

Take local width (w=f+1), outer rank (R=3w-f=2f+3). The center has (30+f) independent local mask coefficients and each leaf has (31-f/2). With (m) masks and (u) observed distinct evaluations, ordinary Reed–Solomon elimination leaves exactly (max(0,min(w,u-m))) independent linear combinations of the (w) signal coefficients, by the Vandermonde rank of all coefficient columns and the first (m) columns. The local masks are independent across domains.

**Recovery.** On a full roster the leaves reach saturation exactly; the center has (f) slots of slack. Each site loss hits at most one leaf, and after (f) physical losses the center suffers no rank loss. The three surviving domains supply at least (3w-f=R) independent local combinations, before outer mixing. Without domain outages, at (b=3f/2) physical losses, rank loss is at most (b+max(0,b-f)=2f), leaving at least (4w-2f=R+1). For failure after one additional physical loss, remove the center and spend (f+1) sites on one leaf, or with no domain loss spend (3f/2+1) sites across two center–leaf overlaps with at most (w) hits on each. The latter loses (2f+2) combined ranks, leaving (R-1).

**Privacy.** Grant the adversary (w) combinations from one whole domain and budget 63 sites for the other three. If at most one other roster yields positive rank, its contribution is at most (w). Otherwise each positive roster consumes its local mask count before yielding any combinations; count overlaps only where both endpoints are positive. For two leaves the rank sum is at most (63-2(31-f/2)=w); for center plus leaf it is at most (63+c-(30+f)-(31-f/2)=w). For all three leaves the upper bound is (63-3(31-f/2) ≤ w); for center plus two leaves it is (63+2c-(30+f)-2(31-f/2)=3f-31 ≤ w). Thus the adversary sees at most (2w=R-1) independent signal combinations. The same argument covers zero or fewer sites and ignores potentially redundant observations from the already-known roster.

## Outer realization and scope

There is a fixed algebraic realization: use evaluation points in GF(64) and the field extension of degree (max(43,4w)). Choose (4w) base-field-linearly independent elements there, one per signal coefficient. The (i)-th coefficient is the evaluation at its corresponding element of a linearized polynomial with (R) coefficients (the first (R-1) independent masks, followed by the secret multiplying the highest Frobenius power). Every attainable collection of independent local combinations has base-field coefficients under elimination. Its arguments are thus independent over GF(64). The Moore determinant gives full rank on any (R) independent rows and full row rank on the first (R-1) mask columns whenever there are fewer than (R) rows. Combined with the independent local masks, this proves exact recovery and perfect privacy, not just an observed count separation. For (f=8) the field has 258 bits (33 whole bytes per share), and covers all 256-bit strings if used to share a 256-bit secret.

For 32-byte shares, a second existence proof chooses an outer (4w) by (R) matrix uniformly over GF(2²⁵⁶), with secret in the last input coordinate and independent uniform masks. For every subset of logical slots the quotient matrix on the signals has full row rank (r) after selection of a basis (and depends only on the local evaluations, not on the outer matrix). Its product with the random outer matrix is uniform (r) by (R). The mask columns must span all (r) rows if (r<R); the full matrix must have column rank (R) if (r ≥ R). For each subset the failure probability is less than (2/2^{256}), by the geometric bound on failure of random column or row independence. Union over at most (2^M) subsets bounds the bad setup probability by (2^{M-255}), in particular (2^{-92}) at (M=163). Thus a good 32-byte matrix exists; no efficient all-subsets certification or fixed matrix is supplied for this variant.

At (f=8), matching ML-KEM-768 1088-byte site capsules, comparing one 32-byte field share plus 16-byte framing tag, the 163-slot existence variant totals 185,168 raw slot bytes vs 195,392 for 172, a 10,224-byte reduction. The 33-byte explicit construction totals 185,331 raw slot bytes (10,061 saved). These are size models, excluding signatures and metadata, not implementation measurements or a post-quantum confidentiality reduction for the star. The original draft's topology-dependent passive and active security-loss estimates do not carry over automatically. Independent review and Lean verification are pending.

## Exact finite replay

Grouped rank/physical fault checks plus exhaustive positive-rank quota checks, `896,320` fixtures total; the (f=8) slice checks 203,381. Replay with stock JavaScript:

```js
const check = (f)=>{const w=f+1, c=3*f/2-1, n=[31+3*f,...Array(3).fill(32+f/2)], m=[n[0]-f-w,...Array(3).fill(n[1]-w)], cap=3*w-f; const groups=[[1,n[0]-3*c],[2,n[1]-c],[4,n[1]-c],[8,n[1]-c],[3,c],[5,c],[9,c]];let exposure=0, controls=0,rank={};
for(let g=0;g<4;g++){let I=[0,1,2,3].filter(i=>i!==g);for(let a=0;a<=w;a++)for(let b=0;b<=w;b++)for(let d=0;d<=w;d++){let q=[0,0,0,0];I.forEach((i,j)=>{const x=[a,b,d][j];q[i]=x?m[i]+x:0});if(q.reduce((s,x)=>s+x,0)-Math.min(q[0],q.slice(1).reduce((s,x)=>s+Math.min(x,c),0))<=63)exposure=Math.max(exposure,w+a+b+d);controls++}}
for(let [F,G] of [[f,[0,1,2,3]],[f+1,[0,1,2,3]],[3*f/2,[-1]],[3*f/2+1,[-1]]])for(let g of G){let min=99,s=[0,0,0,0];function rec(i,b){if(i===7){min=Math.min(min,n.reduce((a,v,j)=>a+(j===g?0:Math.max(0,Math.min(w,v-s[j]-m[j]))),0));controls++;return}const [mask,cnt]=groups[i];let max=Math.min(b,cnt);for(let y=0;y<=max;y++){rec(i+1,b-y);for(let j=0;j<4;j++)if(mask>>j&1)s[j]++}for(let j=0;j<4;j++)if(mask>>j&1)s[j]-=max+1}rec(0,F);rank[F+":"+g]=min}
return{f,c,n,m,cap,exposure,rank,controls}};
for (const f of [2,4,6,8,10]) {
  const t = check(f), B = 3*f/2;
  if (t.exposure !== t.cap-1 || t.rank[B + ":-1"] !== t.cap+1 ||
      t.rank[(B+1) + ":-1"] !== t.cap-1 ||
      [0,1,2,3].some(g => t.rank[f+":"+g] !== t.cap || t.rank[(f+1)+":"+g] >= t.cap))
    throw Error(JSON.stringify(t));
  console.log(t);
}
```
