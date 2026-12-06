# Four more exact nonconcentrated Tomar packet exclusions

The complete chart orbits in the following four nonconcentrated
pencil packet partitions were exhausted. The masks use the same
K333 edge order as the previously published two-zero census.

| Packet masks | Zero stabilizer | Chart orbits | Literal placements | Affine-empty charts | Normalized exteriors | Exterior support failures | Interior support failures | Exact cover failures |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 2967716,46273289,84976722 | 6 | 588 | 13,824 | 566 | 24 | 24 | 0 | 0 |
| 22058274,69878417,42281036 | 12 | 885 | 41,472 | 821 | 625 | 502 | 53 | 70 |
| 2910512,109150787,22156428 | 12 | 903 | 41,472 | 856 | 605 | 457 | 148 | 0 |
| 22058148,69870353,42289226 | 12 | 978 | 46,656 | 877 | 159 | 159 | 0 | 0 |

All 1,413 normalized exteriors fail at the first oriented matched
line, (0,1). The earlier 74-, 330-, and 924-chart exclusions plus
these four cover all seven additional packet orbits from the full
zero-stabilizer-at-least-six projected support run. Those seven
were all positive for projected support before the singleton labels
were assigned. The combined exact-affine follow-up covers 4,682
chart orbits, 4,153 empty charts and 2,435 normalized exteriors, all
excluded. This does not claim a theorem about the other 38 remaining
high-stabilizer packet orbits, the whole pencil profile, or geometry
outside it.

## How the independent checks fit

The replay explicitly enumerates the combined zero and plane action
on the ordered grid placements and obtains one representative per
orbit. It compares every chart's eight affine sign counts against
a literal Latin-square exact-cover emitter. For each emitted exterior,
an orthogonal resolution with fixed interiors would exact-cover all
81 tangent identities. The union of all allowable interiors is safe
for necessary supports: a missing exterior tangent rules out every
pair; if every state on one internal side has some missing required
tangent, no pair can work. In cases passing both checks the primary
pair-cover backtrack makes a complete final decision.

The second replay uses a separate 38-column exact-cover construction
of the geometric row union for all exterior and interior support
failures, followed when necessary by an independently constructed
81-bit exact-cover enumeration on each of 5,184 pairs. The two
replays give identical affine and gate decision logs. The constructive
PG check again has 1,296 geometric rows and three accepted pairs.

Source replay-all.js evaluates the literal affine comparator without
caching or multiplicity compression. Source replay-cache.js optionally
caches each local literal problem and groups options only when their
incidence mask and sign are identical, preserving exact counts with
safe integer checks. They are not used as two independent affine
methods: the affine matrix and literal Latin exact cover are the two
methods. The frozen logs have no accepted pair in this finite scope.

## Replay

Run `./replay.sh` with Node.js and Lean 4.27 (set `LEAN` if needed).
The exact hash of each complete replay log is checked independently in
both modes. This source packet omits the old optional diagnostic caller.
Lean checks aggregate arithmetic only, not the full geometric enumeration.
