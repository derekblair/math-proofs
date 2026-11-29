# No compatible third keeping the split partner of a connected literal

The input `SPLIT-PARTNER.json` is the literal connected/3K9 pair from the connected-retained packet. Hold **only the split auxiliary, index 1**, not its connected partner or the base resolution. Allow every possible omitted Steiner completion and every base resolution for the resulting system retaining this exact split auxiliary grouping. None permits a compatible third line containing the held auxiliary. This is an exact statement about this one literal resolution, not all split graphs, and makes no assertion of priority, disjointness from earlier checked families, or impossibility of order 12. The input pair is already a positive control, validated by the connected-retained packet’s standalone ordinary Lean witness suite.

The retained 81 triples cover exactly the cross point-pairs of three fibres of size nine. The other 36 triples must be an arbitrary independent choice of three labelled STS(9)s. The independent pair exact cover identifies 840 choices on each fibre, each with a unique parallel resolution. There are eight retained-side base re-resolutions and 24² ways to align the omitted parallel classes across fibres, giving 840³ labelled Steiner systems and 840³·8·576=2,731,180,032,000 KTS completions on fixed point labels modulo reordering the base roles. The permitted point-triple choices are fixed by the retained literal classes, not just the abstract graph shape.

The search is the split packet method: a class on any second line must take six pairwise point-disjoint retained triples from six different held auxiliary classes and six different cross base roles. The three uncovered points in each fibre then force its internal block. For each retained-side base resolution and pattern of six cross roles, exact-cover their 54 blocks by nine such packets with no repeated within-fibre point pair. The nine internal blocks in each fibre are the complement of one parallel class in its STS(9); independently reconstruct the three missing triples from the unused pairs or look up those complements in the full labelled STS(9) list. Test every alignment of the resulting four omitted roles and group actual additional auxiliary resolutions by their underlying system and base partition. Finally a potential third requires two distinct added mask sets with intersection exactly one; their resolutions must have no repeated pair of blocks in any cross-class intersection. Every genuine third satisfies these tests. None passes, already without needing any extra projective labeling restriction.

Two exact searches agree: 35,865 packets before base role checks, 476 relevant cross covers with no repeated internal pair, 260 reconstructible choices, 176 aligned added resolutions on **105** live base partitions and **14** distinct labelled STS completions. Breakdown by number of altered fibres:

| Altered fibres | Distinct systems | Live bases | Added resolutions |
|---:|---:|---:|---:|
| 0 | 1 | 10 | 56 |
| 1 | 1 | 12 | 12 |
| 2 | 1 | 18 | 24 |
| 3 | 11 | 65 | 84 |

No degree cap, sample or symmetry reduction is used. The zero-third classification is exact Python and not separately Lean-formalized in this supplemental packet. Definitions are in Tomar [v1](https://hexagonmath.org/pdf/2611.00389v1), Definitions 3.2–3.3.

Replay from this directory:

```sh
sha256sum -c SHA256SUMS
python3 recoordinate.py SPLIT-PARTNER.json 1 > REROOT.json
python3 joint.py REROOT.json
python3 independent.py REROOT.json
```
