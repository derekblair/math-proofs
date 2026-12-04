# One and three flips force larger unpaired directions

These are partial exact reductions in the rank-eight half-distance-160 case of [Lou–Xu–Wang, Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). Neither branch is closed, the overall half-distance bound stays 160, and the replays are not Lean verification.

The [previous short-side restrictions](RANK-EIGHT-D160-FEW-FLIPS-ZERO-PAIR-DIRECTIONS.md) give minimum smaller-side sizes twelve and eleven at one and three corrections respectively. All sides considered here have full affine rank: the deficient-rank local palette needs six or more corrections regardless of pair count. The signed basis bank, scalar spectrum, quadratic phase and exact moment filters produce the following groups. Each is evaluated with the actual opposite support size and correction budget. The counts include local sizes only, not any claim about a solution.

| Total corrections | Smaller side | Local count | Groups | Zero-pair opposite checks | One-pair opposite checks |
|---:|---:|---:|---:|---:|---:|
|1|12|1|3|1|0|
|1|13|0,1|2,10|0,0|0,0|
|3|11|2,3|3,8|0,16|0,0|
|3|12|1,2,3|6,29,70|1,7,160|1,1,0|
|3|13|0,1,2,3 (zero-pair screen)|2,10,122,315|0,0,13,308|0,0,0,0|
|3|13|1,2 (paired screen)|13,122|0,13|0,19|

All opposite checks reject. No two-pair direction is possible at total count three. The duplicated zero-pair subcase in the last row is a control and is not counted twice. Thus both branches have minimum smaller-side size fourteen.

* At one flip the exact paired MacWilliams test of the 39-site set leaves 60,636 integer weight enumerators of minimum fourteen. Each has at least **37 directions of size fourteen through sixteen**. They are all unpaired.
* At three flips the analogous 37-site test leaves 1,789 integer weight enumerators of minimum fourteen. Each has at least 60 directions of size fourteen or fifteen. Three corrections yield at most three unordered pairs, so **at least 57 such directions are unpaired**.

At one flip it now suffices to exclude full-rank unpaired sizes 14–16; at three flips it suffices to exclude sizes 14–15. The fourteen-site covering replay is under way for both.

## Reproduce

From the report directory:

```bash
set -euo pipefail
cd exploratory
export LC_ALL=C
for s in 12 13; do
  sed 's/(TOTAL==5||TOTAL==7||/(TOTAL==1||TOTAL==3||TOTAL==5||TOTAL==7||/' \
    "rank-eight-d160-few-flip-size$s-full.cpp" >/tmp/rm9-small-s$s.cpp
  g++ -O3 -std=c++20 /tmp/rm9-small-s$s.cpp -o /tmp/rm9-small-s$s
done
g++ -O3 -std=c++20 rank-eight-d160-few-zero-pair-fast.cpp -o /tmp/rm9-few-zero-fast
g++ -O3 -std=c++20 rank-eight-d160-short-shelf-cap.cpp -o /tmp/rm9-shelf-cap
paired="$(mktemp ./one-three-paired-screen.XXXXXX)"
sed 's/(12,7)]/(12,7),(13,7)]/' rank-eight-d160-few-flip-full-short-screen.py >"$paired"
trap 'rm -f "$paired"' EXIT
for s in 11 12 13; do
  python3 rank-eight-d160-basis-only-relation-bank.py "$s" 7 > /tmp/rm9-small-s$s.bank
done
for t in 1 3; do
  for s in 11 12 13; do
    /tmp/rm9-few-zero-fast "$s" "$t" </tmp/rm9-small-s$s.bank >/tmp/rm9-small-t$t-s$s-zero
    W9_TOTAL="$t" python3 rank-eight-d160-few-flip-zero-pair-screen.py "$s" 7 \
      </tmp/rm9-small-s$s.bank | cmp - /tmp/rm9-small-t$t-s$s-zero
  done
done
for s in 11 12 13; do
  W9_TOTAL=3 python3 "$paired" "$s" 7 </tmp/rm9-small-s$s.bank >/tmp/rm9-small-t3-s$s-all
done
python3 - <<'PY' >/tmp/rm9-small-flip-replay.manifest
from pathlib import Path
rows=set()
for t in (1,3):
    for s in (11,12,13):
        policies=('all',) if t==3 and s<=12 else ('zero','all') if t==3 else ('zero',)
        for policy in policies:
            p=Path(f'/tmp/rm9-small-t{t}-s{s}-{policy}')
            for line in p.read_text().splitlines():
                z=line.split();d=s-8
                assert z[0]==str(s) and z[1]=='7' and z[4]=='full' and len(z)==6+2*d
                w,k=int(z[2]),int(z[3])
                cap=min(k,t-k) if policy=='all' else 0
                if policy=='all' and s==13 and cap!=1:
                    continue
                e=tuple(map(int,z[5:5+d])); a=tuple(map(int,z[5+d:5+2*d]))
                rows.add((t,s,k,e[0],e[1],a[0],a[1],cap,*[v for pair in zip(e[2:],a[2:]) for v in pair],w))
for row in sorted(rows):
    print(*row)
PY
while read -ra v; do
  t=${v[0]}; s=${v[1]}; k=${v[2]}
  [ "$s" != 11 ] || s=12
  /tmp/rm9-small-s$s "$t" "$k" "${v[@]:3:${#v[@]}-4}"
done </tmp/rm9-small-flip-replay.manifest
/tmp/rm9-shelf-cap 39 14 16 0 14
/tmp/rm9-shelf-cap 37 14 15 3 14
```

The combined 715-row replay manifest, in numeric tuple order, has SHA-256 `ad82acf1083c546efda8abf9d82cf172271543b3c9fee3c88e1f1b074559dc6b`. Every row matched a completed exact replay, with zero survivors.


## The fourteen-site case at one flip is excluded

The [covering bank and signed-kernel replay](RANK-EIGHT-D160-FIVE-FLIP-FOURTEEN-SITE-REPLAY.md) apply with total count one and a different opposite side, of size 25. The 779,831-coordinate cover gives 1,562 scalar-screen rows. The radical screen leaves 1,450; exact signed-kernel equivalence drops 1,356. The remaining 94 representatives include all 57 conservatively undeduplicated large-color cases.

| Local count | Representatives | Scalar placements | Rank-six phases | Opposite mean checks | Survivors |
|---:|---:|---:|---:|---:|---:|
|0|17|17|17|17|0|
|1|77|77|57|8|0|

Thus the one-flip branch has minimum side size fifteen. Repeating the exact 39-site weight enumeration at that minimum leaves 1,177 admissible enumerators. Each has at least **21 directions of size exactly sixteen** (regardless of how many size-fifteen directions it has). With one correction, no direction uses a collapsed pair. It now suffices to exclude full-rank unpaired sides of size exactly sixteen; no separate fifteen-site opposite replay is necessary. The one-flip branch is not closed here. The earlier three-flip statement is unchanged.

For the fourteen-site replay, follow the linked covering recipe but replace the filter total from 5 to 1 in both filters and the first awk output field, and compile the final checker after activating `TOTAL==1` as in the recipe above. The ordered representative manifest has SHA-256 `72d133eaf77f7bf8f8cf3d430acd412c9db861bdede80fc2f99ec8f08721c411`. The weight replay is `/tmp/rm9-shelf-cap 39 15 16 0 15`; it prints `single-min=21`.
