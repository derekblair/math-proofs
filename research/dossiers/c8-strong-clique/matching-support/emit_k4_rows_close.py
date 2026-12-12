"""Produce Lean range proofs referring only to generated checked row names."""
import argparse
p = argparse.ArgumentParser()
p.add_argument("ranges", nargs="+", help="contiguous LO:HI chart spans")
p.add_argument("--shard-size", type=int, default=12)
p.add_argument("--all", action="store_true", help="check complete atlas coverage")
a = p.parse_args()
ranges = [tuple(map(int, s.split(":"))) for s in a.ranges]
assert all(0 <= s < e <= 2637 for s, e in ranges)
assert all(ranges[i-1][1] == s for i, (s, _) in enumerate(ranges) if i)
assert 1 <= a.shard_size <= 24
if a.all:
    assert ranges[0][0] == 0 and ranges[-1][1] == 2637
leaves = [(lo,min(lo+a.shard_size,e)) for s,e in ranges
          for lo in range(s,e,a.shard_size)]
print("namespace C8Skeleton.ContactMask")
print("set_option maxHeartbeats 0")
print("set_option maxRecDepth 50000")
def proof(span):
    start, stop = span[0][0], span[-1][1]
    suffix = f"{start}To{stop}"
    goal = f"theorem rows{suffix} : FourRowsCovered fullRoutingBank supportTree.rows {start} {stop} :="
    if len(span) == 1:
        print(goal)
        print(f"  fourRowsCovered_shard supportTree checkedTreeValid fullRoutingBank {start} {stop}")
        print(f"    pairedNumericRows{suffix} rfl alignShard{suffix} pairedNumericCheck{suffix} routeShard{suffix}")
    else:
        m = len(span)//2
        l = proof(span[:m])
        r = proof(span[m:])
        print(goal + f" fourRowsCovered_join {l} {r}")
    return "rows"+suffix
name = proof(leaves)
print(f"#print axioms {name}")
if a.all:
    print("""theorem rowAtlasLength : supportTree.rows.length = 2637 := by decide +kernel
theorem fullRowsCovered : FourRowsCovered fullRoutingBank supportTree.rows 0 supportTree.rows.length := by
  rw [rowAtlasLength]
  exact rows0To2637
#print axioms fullRowsCovered""")
print("end C8Skeleton.ContactMask")
