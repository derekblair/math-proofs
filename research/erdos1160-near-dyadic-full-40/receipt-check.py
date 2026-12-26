"""Check exact receiver output and exact ordered scoped receipts for each residual."""
import sys
from pathlib import Path

def sections(path):
    result = []
    for line in Path(path).read_text().splitlines():
        if line.startswith("$ python3 "):
            result.append((line, []))
        elif not result and line == "Selected exact replay lines from successful full runs; per-bin diagnostics omitted.":
            continue
        elif line:
            assert result, (path, line)
            result[-1][1].append(line)
    return result

actual, sealed = map(sections, sys.argv[1:])
assert len(actual) == len(sealed) == 3
for idx, ((head, lines), (expected_head, expected)) in enumerate(zip(actual, sealed)):
    assert head == expected_head
    if idx == 0:
        assert lines == expected, head
    else:
        # The original audit receipt intentionally drops some diagnostics.
        # Every reported line and every terminal audit result must match exactly.
        stream = iter(lines)
        for item in expected:
            assert any(line == item for line in stream), (head, item)
        assert lines[-1] == expected[-1]
        keys = ("CHECKED-INTEGER-POWERS", "NORMAL-QUARTILE", "NORMAL-RATIO",
                "S3 RESIDUAL", "JOINT-INCLUDING-UPPER", "EXACT-BOUND-JOINT-RATIO")
        for key in keys:
            assert [x for x in lines if x.startswith(key)] == [
                x for x in expected if x.startswith(key)], (head, key)
print("A40-SEALED-RECEIPT-PASS")
