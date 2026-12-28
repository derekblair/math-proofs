"""Tiny W checker regressions. Use a trusted, locally built packet. No layer I/O."""

import hashlib
import importlib.util
from math import isqrt, prod
from pathlib import Path
import subprocess
import sys

import numpy as np


DIGESTS = {
    "layers.py": "fd366172c8928d8b91a5dad2a2d30792c42e57fd961376ef4bc16118b3d280ed",
    "engine.cpp": "a485f04ae7eff1c7ddf2534c40fded848a77d73afea237705f77cd37d8e7eca5",
}


def load_packet(folder):
    for name, expected in DIGESTS.items():
        if hashlib.sha256((folder / name).read_bytes()).hexdigest() != expected:
            raise ValueError(f"Unexpected source digest for {name}")
    spec = importlib.util.spec_from_file_location("wheel_packet", folder / "layers.py")
    packet = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(packet)
    return packet


def check_primes(w):
    """Check the realized list independently of isp's probable-prime test."""
    primes = list(map(int, w.PR))
    assert len(set(primes)) == len(primes) == 80 and (w.PR == primes).all()
    assert all(2**49 < p < 2**50 for p in primes)
    top = isqrt(max(primes))
    sieve = np.ones(top + 1, dtype=bool)
    sieve[:2] = False
    for i in range(2, isqrt(top) + 1):
        if sieve[i]:
            sieve[i*i::i] = False
    divisors = np.flatnonzero(sieve).astype(np.int64)
    for p in primes:
        assert (p % divisors).all(), p
    print("Prime count, extrema, product bits", len(primes), min(primes),
          max(primes), prod(primes).bit_length())
    return primes


def check_symmetries(w, Q, hr):
    assert len(w.I3) == len(w.S3) == 465 and len(w.I2) == 30
    I = np.arange(465)
    assert np.array_equal(w.AX[w.RV], w.RV[w.AX])
    assert np.array_equal(Q, Q.T)
    assert abs(Q).max() == 8 and abs(hr).max() == 2
    for p in w.G4:
        assert np.array_equal(p[p], I)
        assert np.array_equal(Q[np.ix_(p, p)], Q)
    light = "0,N,X,U,WA,WB,AX,BX,ABX,AA,BB".split(",")
    heavy = "NN,NX,NA,NB".split(",")
    ops = w.ops(light) + [w.A2(w.let(x)) for x in heavy]
    mate = [0, 1, 3, 2, 4, 6, 5, 8, 7, 9, 10, 11, 12, 14, 13, 16, 15,
            17, 19, 18, 20, 21, 23, 22]
    assert len(ops) == len(mate)
    for M, j in zip(ops, mate):
        assert (M >= 0).all() and (M == M.astype(np.int64)).all() and M.max() <= 4
        assert np.array_equal(M[np.ix_(w.AX, w.AX)], ops[j])

    def start(link):
        return w.e0 @ w.H(link, (1, 2))

    N = w.A2(w.let("N"))
    for i, color in enumerate("AB", 1):
        mark = w.H(w.u2("c", 0, i, 0), (0, 2))
        marked_u = w.u2("j", 0, i, 1) + w.u2("j", 1, i, 1)
        split = w.let("W" + color)
        assert np.array_equal(w.bundle("N" + color * 2), split + 2 * marked_u)
        assert np.array_equal(w.bundle("NN" + color), split + marked_u + w.UU)
        for attach in (start, w.A2):
            assert np.array_equal(attach(w.UU) @ mark, attach(marked_u))
            assert np.array_equal(attach(w.let("N")) @ mark @ N,
                                  2 * attach(w.let(color)))
    print("Checked both involutions, Q, 24 operators and rim substitutions")


def hash_fixture(w, Q, hr):
    a = w.e0.astype(np.int32)
    b = a.copy()
    b[[0, 3, 4, 5, 8, 9, 240, 243, 244, 245, 248, 249, 330, 333]] = [
        654, 605, 700, 668, 572, 672, 422, 775, 424, 805, 385, 639, 588, 638
    ]
    rows = np.stack([a, b])
    assert np.array_equal(w.starts(["0"]), a[None])
    assert a[334] == 1 and a.sum() == 1 and a[0] == 0 < b[0]
    assert all(np.array_equal(rows[:, p], rows) for p in w.G4)
    assert (b - a).astype(object) @ w.RND == 1177 * 2**64
    assert (w.hashes(rows) == 1205275418215616265).all()
    assert np.array_equal(w.orep(rows)[0], a[None])
    assert np.array_equal(w.full(rows), a[None])
    stored = w.full(b[None]).astype(np.float32)
    assert w.isin(w.hashes(a[None])[:, 0], np.unique(w.hashes(stored)[:, 0]))[0]
    basis = w.Lst(1)
    basis.add(stored)
    assert w.cert(basis, a[None])[0] == -9
    assert (rows @ Q @ rows.T).tolist() == [[0, 502], [502, -6701750]]
    assert (rows @ Q @ w.full(rows).T >= 0).all() and (rows @ hr >= 0).all()
    print("Reproduced false membership and missed self-pair -6701750")


def overflow_fixture(w, Q, hr):
    u = np.array([p == (0, 0, 0) and lab in ((0, 1, 2), (0, 0, 1), (0, 1, 0))
                  for lab, _, p, _ in w.S3], dtype=np.int32)
    a = w.e0.astype(np.int32)
    m = 13 * 2**20
    s = np.zeros_like(a)
    s[359], s[249] = 77, 24
    assert (u @ Q)[[359, 249]].tolist() == [192, -616]
    assert (a @ Q)[[359, 249]].tolist() == [0, -8]
    batches = [np.stack([m * u - a, s]), (m * u + a)[None]]
    missed = []
    for i, R in enumerate(batches):
        assert R.min() >= 0 and R.max() < 2**24 and (np.gcd.reduce(R, axis=1) == 1).all()
        A = R.astype(np.int64) @ Q
        for j, earlier in enumerate(batches[:i + 1]):
            K = w.full(earlier).astype(np.float32)
            assert len(K) == (3 if j == 0 else 1)
            assert (K.astype(float) @ hr >= 0).all()
            cap = K.max(0).astype(np.int64)
            big = abs(A) @ cap
            assert big.max() < 2**53
            if (i, j) == (1, 0):
                assert (abs(A).astype(object) @ cap)[0] == 9638352115961168064
                assert big[0] == -8808391957748383552
            for selected, dtype in ((big < 2**24, np.float32), (big >= 2**24, float)):
                actual = A[selected].astype(dtype) @ K.T.astype(dtype)
                exact = A[selected].astype(object) @ K.astype(np.int64).T
                assert (actual >= 0).all()
                assert (actual[exact < 0] == 0).all()
                missed.extend(exact[exact < 0].tolist())
    assert missed == [-192, -192]
    print("Reproduced signed guard overflow and two missed -192 pairs")


def nn_guard(w, Q):
    T = w.A2(w.let("NN"))
    assert (T >= 0).all() and (T == T.astype(np.int64)).all()
    c = T.astype(np.int64).max(1)
    c = np.maximum(c, c[w.RV])
    assert all(np.array_equal(c, c[p]) for p in w.G4)
    assert dict(zip(*np.unique(c, return_counts=True))) == {1: 24, 2: 384, 4: 57}
    d = (2**24 - 1) // c
    bound = d.astype(object) @ abs(Q) @ d
    assert bound == 8005498244023044220 < 2**63
    print("NN coordinate bound", bound)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    w = load_packet(Path(sys.argv[1]).resolve())
    primes = check_primes(w)
    if len(sys.argv) == 3:
        subprocess.run([str(Path(sys.argv[2]).resolve())], check=True, text=True,
                       input=" ".join(map(str, primes)) + "\n")
    Q, hr = w.Qmat()
    assert (Q == Q.astype(np.int64)).all() and (hr == hr.astype(np.int64)).all()
    Q, hr = Q.astype(np.int64), hr.astype(np.int64)
    check_symmetries(w, Q, hr)
    hash_fixture(w, Q, hr)
    overflow_fixture(w, Q, hr)
    nn_guard(w, Q)


if __name__ == "__main__":
    main()
