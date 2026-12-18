"""Compare exact ordered terminal scopes, preserving sealed source receipts."""
import sys
from pathlib import Path

TITLE = "# Ordered terminal excerpts"
KEYS = (
    "DOUBLED-LOW", "COMBINED-HIGH-CZ-LEFTOVER", "ALLOCATION ",
    "DEFECT6-CHART-BOUND", "COMBINED-DEFECT6-LEFTOVER", "WEIGHTED-Z-CHECKED-INTEGER-POWERS",
    "45 ", "BY-Y ", "Y-ZERO-RATIO", "NORMAL-QUARTILE", "NORMAL-RATIO", "S3 MASKED",
    "S3 RESIDUAL", "JOINT-INCLUDING-UPPER", "EXACT-BOUND-JOINT-RATIO",
    "CHECKED-INTEGER-POWERS",
)

def sections(path):
    result = []
    for line in Path(path).read_text().splitlines():
        if line.startswith("$ python3 "):
            result.append((line, []))
        elif not result and line == TITLE:
            continue
        elif line:
            assert result, (path, line)
            result[-1][1].append(line)
    return result

actual, sealed = map(sections, sys.argv[1:])
assert len(actual) == len(sealed) == 3
for (head, lines), (expected_head, expected) in zip(actual, sealed):
    assert head == expected_head
    assert expected and lines and lines[-1] == expected[-1], head
    assert [x for x in lines if x.startswith(KEYS)] == expected, head
ratio = next(x for x in sealed[-1][1] if x.startswith("EXACT-BOUND-JOINT-RATIO "))
_, num, scale = ratio.split()
count_lines = [x for _,ss in sealed for x in ss if x.startswith(("WEIGHTED-Z-CHECKED-INTEGER-POWERS ", "CHECKED-INTEGER-POWERS "))]
assert (int(num), int(scale)) == (102041, 10**24)
assert int(num)+1 < int(scale)
assert list(map(lambda x:int(x.rsplit(" ",1)[1]),count_lines)) == [54934473,195311248,256649639]
assert sum(int(x.rsplit(" ",1)[1]) for x in count_lines)==506895360
print("A45-SEALED-RECEIPT-PASS")
