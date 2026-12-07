#!/usr/bin/env python3
"""Bit-for-bit parity of the 72 upstream .oleans (13 K4D13 + 38 KGLow + 21 KGen) used read-only by K4D12,
against k4d13/OLEAN_HASHES_build.sha256 (PR #237's build manifest)."""
import hashlib, os, sys
MAN = "/workspace/research/STRC6/k4d13/OLEAN_HASHES_build.sha256"
U = os.environ.get("UPSTREAM_K4D13", "/tmp/K4D13")   # override for the #237 olean dirs (Neon #244 MINOR-5)
ROOT = {"K4D13": U + "/olean", "KGLow": U + "/kglow_olean", "KGen": U + "/kgen_olean"}
bad = n = 0
for line in open(MAN):
    if not line.strip(): continue
    d, rel = line.split(None, 1); rel = rel.strip().lstrip("./")
    p = os.path.join(ROOT[rel.split("/")[0]], rel); n += 1
    a = hashlib.sha256(open(p, "rb").read()).hexdigest() if os.path.exists(p) else "MISSING"
    if a != d: bad += 1; print("MISMATCH", rel, a)
print(f"[{'PASS' if bad == 0 else 'FAIL'}] upstream parity {n - bad}/{n}")
sys.exit(1 if bad else 0)
