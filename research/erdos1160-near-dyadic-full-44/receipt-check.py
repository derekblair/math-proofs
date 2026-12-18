"""Compare exact ordered terminal scopes, preserving sealed source receipts."""
import sys
from pathlib import Path

TITLE = "# Exact ordered terminal excerpts. Controllers also print diagnostics."
KEYS = (
    "DOUBLED-LOW", "COMBINED-HIGH-CZ-LEFTOVER", "ALLOCATION ",
    "DEFECT6-CHART-BOUND", "COMBINED-DEFECT6-LEFTOVER", "WEIGHTED-Z-CHECKED-INTEGER-POWERS",
    "44 ", "BY-Y ", "Y-ZERO-RATIO", "NORMAL-QUARTILE", "NORMAL-RATIO", "S3 MASKED",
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
print("A44-SEALED-RECEIPT-PASS")
