"""Tiny W checker regressions. Use a trusted, locally built packet. No layer I/O."""

import hashlib
import importlib.util
from pathlib import Path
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
    Q, hr = w.Qmat()
    assert (Q == Q.astype(np.int64)).all() and (hr == hr.astype(np.int64)).all()
    Q, hr = Q.astype(np.int64), hr.astype(np.int64)
    hash_fixture(w, Q, hr)
    overflow_fixture(w, Q, hr)
    nn_guard(w, Q)


if __name__ == "__main__":
    main()
