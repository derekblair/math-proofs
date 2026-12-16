"""Find and certify incompatible linear conditions on the global offsets."""

from itertools import combinations
from pathlib import Path

import numpy as np

from local_tests import NS, OPTIONS
from signs import (D, FRAMES, GENERATORS, P, affine, analyze, arrays, decode, form,
                   image, lift, move, orbits, pos, proof, rref, solve, vec)


def digits(keys, n):
    return (np.array(keys)[:, None] // 3**np.arange(n-1, -1, -1)[None, :] % 3).astype(np.int32)


def offset_map(g):
    """Pull local coefficients back to the original (cell, column) variables."""
    points, dirs, factors = affine(*g)
    tags = np.zeros((36, 36), np.int32)
    for u, y in P[3:]:
        p = points[pos(u, (-u*y) % 3)]
        for d in D:
            c = 0 if d == 0 else 1 + form(d, (u, y))
            tags[4*pos(u, y)+d, 4*p+dirs[c]] = factors[c]
    return tags % 3


def constraints(w):
    """Seek a form forced nonzero by one frame and zero by a few others.

    Each row of K eliminates the site variables. The admissible keys are
    vectors of slope values for K, so their annihilator H gives necessary
    homogeneous constraints on the global offsets.
    """
    data = []
    for g in FRAMES:
        s = lift(move(decode(w, False), g, False))
        _, _, offset = arrays(s)
        keys, probes, ok = analyze(s)
        allowed = digits(ok, len(keys))
        pullback = keys @ offset @ offset_map(g) % 3
        h = rref(allowed.T)[2]
        assert np.all(h @ allowed.T % 3 == 0)
        data.append((keys, probes, pullback, allowed, h))

    for count in range(1, 4):
        for group in combinations(range(12), count):
            m = np.vstack([data[i][4] @ data[i][2] % 3 for i in group])
            for target, (keys, _, pullback, allowed, _) in enumerate(data):
                # A relation between the target and the stacked zero forms.
                rows = rref(np.vstack((pullback, m)))[2][:, :len(keys)]
                valid = np.all(allowed @ rows.T % 3 != 0, axis=0)
                if not np.any(valid):
                    continue
                t = rows[np.nonzero(valid)[0][0]]
                value = t @ pullback % 3
                b = solve(m, value)[0]
                chosen = []
                for i in group:
                    h = data[i][4]
                    coeff = b[:len(h)] @ h % 3
                    chosen.append((i, coeff))
                    b = b[len(h):]
                assert np.array_equal(sum(c @ data[i][2] for i, c in chosen) % 3, value)
                assert all(np.all(data[i][3] @ c % 3 == 0) for i, c in chosen)
                return data, chosen, (target, t)
    raise ValueError(f"no offset contradiction for {w}")


def reject(w):
    data, chosen, target = constraints(w)
    assert 1 <= len(chosen) <= 2
    src = f"""import MathProofs.TomarPencil.SignConstraint

/-! Incompatible offset equations for array {w}. -/
namespace {NS}

{OPTIONS}"""
    offsets, symbols = [], []
    for m, (i, t) in enumerate(chosen + [target]):
        keys, probes, pullback, _, _ = data[i]
        all_keys = digits(range(3**len(keys)), len(keys))
        nz = m == len(chosen)
        # Generate missing-value witnesses only under the contrary assumption.
        required = (all_keys @ t % 3 == 0) == nz
        test = proof(keys, probes, required)
        q = f"{w}_{m}"
        off = f"offset{q}"
        src += f"""def witness{q} : Test :=
  {test}

def {off} : Vec := {vec(t @ pullback % 3)}

theorem infer{q} :
    inferAt (array {w}) {i} witness{q} {vec(t @ keys % 3)} {off} {str(nz).lower()} = true := by
  decide +kernel

"""
        symbols.append(q)
        offsets.append(off)
    src += f"""theorem reject{w} : ¬ Candidate (array {w}) := by
  rintro ⟨O,h⟩
  have no := (infer_ok h infer{symbols[-1]}).not.mpr (by decide)
  apply no
"""
    for i, q in enumerate(symbols[:-1]):
        src += f"  have a{i} := (infer_ok h infer{q}).mpr rfl\n"
    if len(chosen) == 2:
        x, y, z = offsets
        src += f"  rw [show {z} = {x}.plus {y} by decide +kernel,Vec.dot_plus,a0,a1,add_zero]\n"
    else:
        src += "  exact a0\n"
    Path(f"SignReject{w}.lean").write_text(src + f"\nend {NS}\n")


def generate(pool):
    reps = [x for x, _ in orbits(pool, False) if x]
    assert len(reps) == 5
    for w in reps:
        reject(w)
    src = "".join(f"import MathProofs.TomarPencil.SignReject{x}\n" for x in reps)
    src += f"""
/-! Reduce the 180 nonpositive survivors to five checked arrays by
affine transformations. Each edge of the reduction is verified here. -/
namespace {NS}

{OPTIONS}"""
    left = set(pool) - {0} - set(reps)
    images = [image(g, False) for g in GENERATORS]
    while left:
        before = len(left)
        for x in sorted(left):
            for i, action in enumerate(images):
                y = action(x)
                if y in left:
                    continue
                assert y in pool and y
                src += f"""theorem reject{x} : ¬ Candidate (array {x}) :=
  array_move gen{i}_ok (by decide +kernel) reject{y}

"""
                left.remove(x)
                break
        assert before > len(left)
    src += """theorem pool_ok : ∀ w ∈ pool, Candidate (array w) → w = 0 := by
  unfold pool
"""
    for w in pool:
        term = "fun _ => rfl" if w == 0 else f"fun h => (reject{w} h).elim"
        src += f"  refine List.forall_mem_cons.mpr ⟨{term},?_⟩\n"
    src += "  simp\n\n"
    Path("SignPool.lean").write_text(src + f"end {NS}\n")
