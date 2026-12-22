"""Exact-cover tapes for transversals, spreads and fifth columns."""

from functools import reduce
from itertools import combinations, product
from operator import or_
from pathlib import Path

from packing import bits, mask, packed, word

F = range(3)


def blocks(t):
    """The first 81 entries are rows, the other 48 are affine lines."""
    for u, i, a, b in product(F, repeat=4):
        yield (3*u + a, 9 + 3*i + b,
               18 + 3*((i+u) % 3) + (b+a+t*(i-u)) % 3,
               27 + 3*((i-u) % 3) + (b-a-t*(i+u)) % 3)
    for c, d, k in product(range(4), range(4), F):
        yield (36+d, *(9*c+x for x in range(9)
                       if (x//3 if d == 0 else x%3 + (d-1)*(x//3)) % 3 == k))


def dual(rows, size):
    at = [0] * size
    for i, row in enumerate(rows):
        for j in row:
            at[j] |= 1 << i
    return at


def search(rows, size, finish, first=None):
    """Record all children, including forced choices, at a smallest column.

    Node headers encode the object and number of choices. Each pointer has
    ten low bits for the chosen row. At full depth it holds a witness.
    """
    at = dual(rows, size)
    flat = list(map(mask, rows))
    ban = [reduce(or_, (at[j] for j in row)) for row in rows]
    tape = []

    def visit(live, left, chosen):
        if not left:
            return finish(chosen)
        p = min(bits(left), key=lambda j: (live & at[j]).bit_count())
        choices = live & at[p]
        start = len(tape)
        tape.append(p + 256*choices.bit_count())
        tape.extend([0] * choices.bit_count())
        for h, i in enumerate(bits(choices), 1):
            addr = visit(live & ~ban[i], left ^ flat[i], chosen | (1 << i))
            tape[start + h] = i + 1024*addr
        return start

    live, left, chosen = (1 << len(rows)) - 1, (1 << size) - 1, 0
    if first is not None:
        live &= ~ban[first]
        left ^= flat[first]
        chosen |= 1 << first
    visit(live, left, chosen)
    return tape


def enumerate_covers(rows, size):
    result = []

    def finish(chosen):
        result.append(tuple(bits(chosen)))
        return 0

    return result, search(rows, size, finish)


def base(t, board, trans, spreads, tape_t, tape_s):
    """Emit matrices, transposes and membership indices."""
    ns = f"TomarPencil.Uniform.Cover.Case{t}"
    src = f"""import MathProofs.TomarPencil.CoverData

/-! Incidences and exhaustive indices at t = {t}. -/
namespace {ns}

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

"""
    tables = [
        ("blockCode", [packed(b, 8) for b in board], 32),
        ("short", dual(board[:81], 36), 81),
        ("full", dual(board, 40), 129),
        ("tcode", [packed(r, 8) for r in trans], 72),
        ("byRow", dual(trans, 81), len(trans)),
        ("byBlock", dual(spreads, 129), len(spreads)),
        ("tapeT", tape_t, 32),
        ("tapeS", tape_s, 32),
    ]
    for name, entries, width in tables:
        src += word(name, entries, width)
    src += f"""def board : Board := ⟨blockCode,short,full⟩
def trans : Index := ⟨{len(trans)},byRow⟩
def free : Index := ⟨{len(spreads)},byBlock⟩

theorem check_board : board.verified = true := by decide +kernel

theorem check_trans : lists board.T trans 9 tapeT = true := by decide +kernel

theorem check_spreads : lists board.S free 10 tapeS = true := by decide +kernel

theorem check_parts : (parts trans tcode).valid = true := by decide +kernel

end {ns}
"""
    Path(f"CoverBase{t}.lean").write_text(src)


def partition(t, board, trans, spreads, root=None):
    at = dual(trans, 81)
    through = dual(spreads, 129)
    kill = [reduce(or_, (through[a] & through[b] for a, b in combinations(row, 2)))
            for row in trans]
    pairs = [(a+256*b, through[a] & through[b], at[a] & at[b] if b < 81 else 0)
             for a, b in combinations(range(129), 2) if not mask(board[a]) & mask(board[b])]
    pairs.sort(key=lambda x: x[1].bit_count())
    leaves = [0, 0]

    def witness(chosen):
        live = (1 << len(spreads)) - 1
        for i in bits(chosen):
            live &= ~kill[i]
        for tag, both, same in pairs:
            if not live & both and not chosen & same:
                leaves[0] += 1
                return tag
        for q, row in enumerate(trans):
            if any(chosen & at[a] & at[b] for a, b in combinations(row, 2)):
                continue
            if any(live & kill[q] & through[i] for i in range(81) if i not in row):
                continue
            leaves[1] += 1
            return 65536 + q
        raise ValueError(f"unrejected partition {chosen}")

    tape = search(trans, 81, witness, root)
    ns = f"TomarPencil.Uniform.Cover.Case{t}"
    suffix = "" if root is None else f"At{root}"
    src = f"""import MathProofs.TomarPencil.CoverBase{t}
import MathProofs.TomarPencil.CoverReject

/-! Partition certificate, with {leaves[0]} pair and {leaves[1]} nine-row witnesses. -/
namespace {ns}

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

"""
    src += word("trace" + suffix, tape, 32)
    if root is None:
        src += """def catalog : Catalog := ⟨board,trans,free,tcode⟩

theorem sound : Sound catalog := by
  have h := lists_ok check_board check_trans check_spreads
  exact ⟨h.1,h.2,Matrix.checked _ check_parts⟩

theorem check_trace :
    catalog.X.test catalog.scan trace 9 0 (low free.width) = true := by decide +kernel

theorem impossible : Choice board → False := Catalog.impossible sound check_trace
"""
    else:
        src += f"""theorem check{suffix} :
    Catalog.rooted ⟨board,trans,free,tcode⟩ {root} trace{suffix} = true := by decide +kernel
"""
    Path(f"CoverPart{t}{suffix}.lean").write_text(src + f"\nend {ns}\n")


def permutation(g, origin, index):
    """Transform points in each of the four affine columns and on the axis."""
    vectors = [(1, 0), (0, 1), (1, 1), (-1, 1)]
    r, s, x, y, k, m = g
    p, q, v, w = origin
    pts = [None] * 40
    for new, (a, b) in enumerate(vectors):
        (old, f), = [(c, f) for c, (u, i) in enumerate(vectors) for f in (1, 2)
                     if (a*r + b*x - u*f) % 3 == (a*s + b*y - i*f) % 3 == 0]
        u, i = vectors[old]
        for h, ell in product(F, repeat=2):
            j = h - u*p - i*q
            t = ell - u*v - i*w
            pts[old*9+3*h+ell] = new*9 + 3*((f*j) % 3) + f*(k*t+m*j) % 3
    pts[36] = 36
    for d in F:
        pts[37+d] = 37 + (k*d-m) % 3
    moves = [index[tuple(sorted(pts[j] for j in row))] for row in index]
    return [moves.index(i) for i in range(129)], [pts.index(i) for i in range(40)]


def representatives(trans, board):
    """Visit the orbits of transversals containing the first row."""
    labels = list(product(F, repeat=4))
    index = {tuple(sorted(row)): i for i, row in enumerate(board)}
    indices = {row: j for j, row in enumerate(trans)}
    used, roots = {}, []
    for j, root in enumerate(trans):
        if 0 not in root or j in used:
            continue
        roots.append(j)
        for g in product(F, repeat=6):
            r, s, x, y, k, m = g
            if not (r*y-s*x)*k % 3:
                continue
            for anchor in root:
                p, q, v, w = labels[anchor]

                def apply(h):
                    u, i, a, b = labels[h]
                    u -= p
                    i -= q
                    a = (a-v)*k + m*u
                    b = (b-w)*k + m*i
                    return (27*((u*r+i*s) % 3) + 9*((u*x+i*y) % 3)
                            + 3*((a*r+b*s) % 3) + (a*x+b*y) % 3)

                z = indices[tuple(sorted(map(apply, root)))]
                if z not in used:
                    moves, pts = permutation(g, labels[anchor], index)
                    used[z] = packed([j] + moves + pts, 8)
    assert roots == [0, 1] and len(used) == 72
    return used, roots


def moves(used, count):
    src = """import MathProofs.TomarPencil.CoverPerm
import MathProofs.TomarPencil.CoverBase0

/-! For every transversal through row zero we supply an automorphism
taking it to transversal 0 or 1. -/
namespace TomarPencil.Uniform.Cover.Case0

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def catalog : Catalog := ⟨board,trans,free,tcode⟩

theorem sound : Sound catalog := by
  have h := lists_ok check_board check_trans check_spreads
  exact ⟨h.1,h.2,Matrix.checked _ check_parts⟩

"""
    positions = {j: i for i, j in enumerate(used)}
    src += word("indexOf", [positions.get(i, 0) for i in range(count)], 8)
    src += word("moveData", list(used.values()), 1360)
    src += """def move (j : ℕ) : Move :=
  let w := moveData (indexOf j)
  ⟨fun i => field w 8 (i+1),fun x => field w 8 (x+130),w % 256⟩

theorem check_moves : every (fun j => !(catalog.X.row j).contains 0 ||
    ((move j).check catalog j && decide ((move j).dest ≤ 1))) catalog.trans.width = true := by
  decide +kernel

end TomarPencil.Uniform.Cover.Case0
"""
    Path("CoverMoves.lean").write_text(src)


def generate():
    for t in F:
        board = list(blocks(t))
        trans, tape_t = enumerate_covers(board[:81], 36)
        spreads, tape_s = enumerate_covers(board, 40)
        base(t, board, trans, spreads, tape_t, tape_s)
        if t:
            partition(t, board, trans, spreads)
        else:
            used, roots = representatives(trans, board)
            moves(used, len(trans))
            for j in roots:
                partition(t, board, trans, spreads, j)
