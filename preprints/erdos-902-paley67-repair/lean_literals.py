"""Print the literal tables of the Lean model (PaleyRepair/Model.lean, PaleyRepair/Holes.lean).

Nothing here is trusted by the Lean proof: Model.lean proves every mask equal to the Paley
definition, and Holes.lean re-derives the hole list by scanning all C(66, 4) four-sets.
"""
from itertools import combinations

p = 67
sqset = {(t * t) % p for t in range(p)}  # includes 0


def arc(i, j):
    """i -> j in the Paley tournament P67."""
    return i != j and ((j - i) % p) in sqset


sqMask = sum(1 << n for n in sqset)
inP = [sum(1 << i for i in range(p) if arc(i, j)) for j in range(p)]
inT = [sum(1 << i for i in range(66) if arc(i, j)) for j in range(66)]
maskA = sum(1 << x for x in range(66) if arc(66, x))
holes = [q for q in combinations(range(66), 4)
         if inT[q[0]] & inT[q[1]] & inT[q[2]] & inT[q[3]] == 0]
assert bin(maskA).count("1") == 33 and len(holes) == 330
assert all(maskA >> x & 1 for h in holes for x in h)

print("sqMask :=", sqMask)
print("maskA :=", maskA)
print("inMaskT := [" + ", ".join(map(str, inT)) + "]")
print("inMaskP := [" + ", ".join(map(str, inP)) + "]")
print("holeLists := [" + ", ".join("[%d, %d, %d, %d]" % h for h in holes) + "]")
