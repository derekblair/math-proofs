# Power-of-two cycles in abelian prism covers

Every abelian voltage cover of every prism graph contains a simple cycle of length at most 32 that is a power of two, for any abelian group and any assignment of gains. A local four-cell ladder certificate suffices for all prisms with five or more columns. The separately checked cube and triangular prism need at most 16. The same certificate method verifies full-kernel bounds for K4, K3,3, the pentagonal prism, and the Petersen graph.

- [Prism and ladder proof](ladder-prism-proof.md)
- [Six cubic base graphs and exact certificate method](six-bases-proof.md)

```sh
node check-base-identities.js cert.json ladder-P5.json
node verify.js cert.json
node verify.js ladder-P5.json
```

The checker enumerates every collision branch using exact lattice arithmetic, not a sample of groups. It also checks the finite witnesses used for the individual sharp bounds through an exhaustive short-cycle absence check in the maximal abelian cover and transfer modulo 33. This does not resolve the general Erdős–Gyárfás conjecture, arbitrary nonabelian covers, or the family-wide sharp bounds for longer prisms. There is no Lean claim or claim of global priority. The certificate method is due here to [Cinna Davis’s subdivided tetrahedron result](https://itsdavis.com/solved-conjectures/results/erdos-gyarfas-abelian-covers/proof/), with different literal base fixtures and bounds in this tranche.
