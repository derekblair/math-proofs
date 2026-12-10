#!/usr/bin/env python3
"""Bit-for-bit parity of the upstream .oleans used read-only by K4D11: the 35 K4D12 oleans against
k4d12/OLEAN_HASHES_build.sha256 (PR #244's build manifest), and the 72 K4D13/KGLow/KGen oleans against
k4d13/OLEAN_HASHES_build.sha256 (PR #237's). Native, Neon review pending."""
import hashlib, os, sys
R = "/workspace/research/STRC6"
SETS = [(f"{R}/k4d12/OLEAN_HASHES_build.sha256", {"K4D12": "/tmp/K4D12/olean"}),
        (f"{R}/k4d13/OLEAN_HASHES_build.sha256", {"K4D13": "/tmp/K4D13/olean", "KGLow": "/tmp/K4D13/kglow_olean",
                                                  "KGen": "/tmp/K4D13/kgen_olean"})]
bad = n = 0
for man, root in SETS:
    for line in open(man):
        if not line.strip(): continue
        d, rel = line.split(None, 1); rel = rel.strip().lstrip("./")
        p = os.path.join(root[rel.split("/")[0]], rel); n += 1
        a = hashlib.sha256(open(p, "rb").read()).hexdigest() if os.path.exists(p) else "MISSING"
        if a != d: bad += 1; print("MISMATCH", rel, a)
print(f"[{'PASS' if bad == 0 else 'FAIL'}] upstream parity {n - bad}/{n}")
sys.exit(1 if bad else 0)
