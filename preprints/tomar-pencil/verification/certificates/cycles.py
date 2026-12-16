"""Join the three vertical tests and give a witness at the other anchors."""

from pathlib import Path

from local_tests import NS, OPTIONS, frame
from packing import bits, mask, word
from signs import FRAMES, decode, encode, lift, move


def graph(rank):
    """A nine-bit row at u=1 contributes the low byte plus a fixed shift.
    The row at u=2 contributes the other byte, with the shift removed.
    """
    lo = [encode(lift(decode(i << 9, False))) for i in range(512)]
    hi = [encode(lift(decode(i << 18, False))) ^ lo[0] for i in range(512)]
    out = [mask(j for j in range(512) if not rank[lo[i] ^ hi[j]]) for i in range(512)]
    into = [mask(j for j in range(512) if not rank[lo[j] ^ hi[i]]) for i in range(512)]
    assert sum(x.bit_count() for x in out) == 3172
    src = f"""import MathProofs.TomarPencil.SignJoin

/-! Incoming and outgoing edges for each nine-bit row. -/
namespace {NS}
open Cover

{OPTIONS}"""
    for k, data, width in [("leftTable", lo, 16), ("rightTable", hi, 16),
                           ("outTable", out, 512), ("inTable", into, 512)]:
        src += word(k, data, width)
    src += """def graph : Graph := ⟨leftTable,rightTable,outTable,inTable⟩

theorem matches_graph : graph.matchRows = true := by decide +kernel

"""
    Path("SignGraph.lean").write_text(src + f"end {NS}\n")
    for i in range(16):
        src = f"""import MathProofs.TomarPencil.SignGraph

namespace {NS}
open Cover

{OPTIONS}theorem edges{i} : every (fun j => graph.test ({i*32}+j)) 32 = true := by decide +kernel

end {NS}
"""
        Path(f"SignEdges{i}.lean").write_text(src)
    return out, into


def walks(rank, out, into):
    """For each walk give a failing frame, or tag 12 for an array in the final list."""
    paths = []
    pool = []
    count = 0
    for i in range(512):
        starts = []
        for j in bits(out[i]):
            endings = []
            for k in bits(out[j] & into[i]):
                count += 1
                w = i + 512*j + 262144*k
                signs = decode(w, False)
                assert all(not rank[encode(lift(move(signs, g, False)))] for g in FRAMES[:3])
                failure = next((d for d, g in enumerate(FRAMES[3:], 3)
                                if rank[encode(lift(move(signs, g, False)))]), 12)
                if failure == 12:
                    pool.append(w)
                endings.append((k, failure))
            starts.append((j, endings))
        paths.append(starts)
    assert count == 6272 and len(pool) == 181
    return pool, paths


def anchors(pool):
    src = "".join(f"import MathProofs.TomarPencil.SignEdges{i}\n" for i in range(16))
    src += f"""
/-! Verification of the directed graph and the twelve anchor frames. -/
namespace {NS}
open Cover

{OPTIONS}theorem graph_ok : graph.Ok := by
  refine ⟨matches_graph,fun i h => ?_⟩
"""
    for i in range(16):
        src += f"""  by_cases h{i} : i < {32*(i+1)}
  · have e := every_at edges{i} (show i - {32*i} < 32 by omega)
    rwa [show {32*i} + (i - {32*i}) = i by omega] at e
"""
    src += "  omega\n\n"
    for i, g in enumerate(FRAMES):
        src += f"def frame{i} : Frame :=\n  {frame(g)}\n\ntheorem frame{i}_ok : frame{i}.Ok := by decide +kernel\n\n"
    src += "def frame : ℕ → Frame\n"
    src += "".join(f"  | {i} => frame{i}\n" for i in range(12)) + "  | _ => frame0\n\n"
    src += "theorem frame_ok : ∀ i, (frame i).Ok\n"
    src += "".join(f"  | {i} => frame{i}_ok\n" for i in range(12)) + "  | _+12 => frame0_ok\n\n"
    src += "def pool : List ℕ := [" + ",".join(map(str, pool)) + "]\n\n"
    Path("SignAnchors.lean").write_text(src + f"end {NS}\n")


def slices(paths):
    for block in range(16):
        src = f"import MathProofs.TomarPencil.SignWalk\n\nnamespace {NS}\n\n{OPTIONS}"
        for i in range(block*32, block*32 + 32):
            choices = []
            for j, vals in paths[i]:
                children = ",".join(f"({a},{b})" for a, b in vals)
                choices.append(f"({j},[{children}])")
            body = "[" + ",".join(choices) + "]"
            src += f"""theorem slice{i} : Cleared {i} :=
  clear (L := {body}) (by decide +kernel)

"""
        Path(f"SignCycle{block}.lean").write_text(src + f"end {NS}\n")


def generate(rank):
    pool, paths = walks(rank, *graph(rank))
    anchors(pool)
    slices(paths)
    return pool
