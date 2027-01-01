#!/usr/bin/env python3
"""Reject corrupted packet receipts.

Argument: the columns.jsonl written by urm-bit-pass-check.sh. Check the
original before testing altered step counts, query, sweep and matrix
bits, the links tape and truncation to thirteen or fifteen fields.
"""
import copy
import json
from pathlib import Path
from runpy import run_path
import sys


audit = run_path(str(Path(__file__).with_name("urm-column-audit.py")))


def main():
    [output] = sys.argv[1:]
    rejected = 0
    packets = 0
    with open(output) as source:
        for i, (case, line) in enumerate(zip(audit["cases"](), source, strict=True), 1):
            audit["check"](case, line)
            record = json.loads(line)
            receipt = record[-1]
            named = bool(receipt[12])
            corruptions = []
            if named:
                for field, change in ((11, lambda v: v + 1), (13, lambda v: v + 1), (8, lambda v: v + 1),
                                      (10, lambda v: v + 1), (10, lambda v: v - 1)):
                    bad = copy.deepcopy(record)
                    bad[-1][field] = change(bad[-1][field])
                    corruptions.append(bad)
                for field in (9, 12, 14):
                    bits = receipt[field]
                    for j in (0, len(bits) // 2, len(bits) - 1):
                        for kind in ("flip", "drop", "swap"):
                            bad = copy.deepcopy(record)
                            if kind == "flip":
                                bad[-1][field] = bits[:j] + ("1" if bits[j] == "0" else "0") + bits[j+1:]
                            elif kind == "drop":
                                bad[-1][field] = bits[:j] + bits[j+1:]
                            else:
                                k = (j + 1) % len(bits)
                                lo, hi = min(j, k), max(j, k)
                                bad[-1][field] = (bits[:lo] + bits[hi] + bits[lo+1:hi] + bits[lo]
                                                  + bits[hi+1:]) if hi > lo else bits
                            if bad[-1][field] != bits:
                                corruptions.append(bad)
            # Links always takes at least the two exit steps. For a real
            # arc, damage just one copy bit, swap the nodes, drop one arc
            # or interchange two whole arcs without changing their tags.
            bad = copy.deepcopy(record)
            bad[-1][15] += 1
            corruptions.append(bad)
            tape = receipt[16]
            node = 2*case[0]+4
            arc = 2*node
            if tape:
                changes = ["0" + tape[1:], tape[node:arc] + tape[:node] + tape[arc:], tape[arc:]]
                if len(tape) >= 2*arc:
                    changes.append(tape[arc:2*arc] + tape[:arc] + tape[2*arc:])
            else:
                changes = ["1111" + "0"*(node-4) + "1100" + "0"*(node-4)]
            for altered in changes:
                bad = copy.deepcopy(record)
                bad[-1][16] = altered
                corruptions.append(bad)
            for length in (13, 15):
                bad = copy.deepcopy(record)
                bad[-1] = receipt[:length]
                corruptions.append(bad)
            for bad in corruptions:
                try:
                    audit["check"](case, json.dumps(bad))
                except (ValueError, TypeError):
                    rejected += 1
                else:
                    raise ValueError(f"fixture {i}: corruption accepted: {bad[-1][8:]}")
            packets += 1
    print(f"PASS {rejected} corrupted receipts rejected on {packets} packets")


if __name__ == "__main__":
    main()
