"""Emit local exclusions, the descent table and all path checks."""

from pathlib import Path

from packing import word
from signs import GENERATORS, affine, analyze, decode, encode, image, move, orbits, proof

NS = "TomarPencil.Uniform.Sign"
OPTIONS = "set_option maxHeartbeats 6000000\nset_option maxRecDepth 100000\n\n"


def frame(g):
    r, s, x, y, i, j = g
    _, d, f = affine(*g)

    def table(a):
        return (f"(fun k => if k = 0 then {a[0]} else if k = 1 then {a[1]} "
                f"else if k = 2 then {a[2]} else {a[3]})")

    return f'''⟨fun p => ({r}*p.1+{s}*p.2+{i},{x}*p.1+{y}*p.2+{j}),
    fun p => ({r}*p.1+{s}*p.2,{x}*p.1+{y}*p.2),
    {table(d)},
    {table(["true" if i < 0 else "false" for i in f])}⟩'''


def exclusions():
    """Find the failed words and a generator reducing each non-root depth."""
    rank = [0] * 65536
    failed = {}
    actions = [image(g) for g in GENERATORS]
    for root, orbit in orbits(range(65536)):
        keys, probes, ok = analyze(decode(root))
        if len(ok):
            continue
        failed[root] = proof(keys, probes)
        front = {root}
        rank[root] = 1
        depth = 1
        while front:
            previous = set()
            for w in orbit:
                if rank[w]:
                    continue
                for i, action in enumerate(actions):
                    if action(w) in front:
                        previous.add(w)
                        rank[w] = depth*4 + i
                        break
            front = previous
            depth += 1
        assert all(rank[w] for w in orbit)
    assert len(failed) == 182 and rank.count(0) == 793
    return rank, failed


def rejected(n, pairs):
    src = """import MathProofs.TomarPencil.SignCode

/-! Representatives excluded by the local slope test. -/
namespace TomarPencil.Uniform.Sign

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

"""
    for w, text in pairs:
        src += f"""def test{w} : Test :=
  {text}

theorem bad{w} : ¬ Possible (decode {w}) :=
  impossible (A := test{w}) (by decide +kernel)

"""
    Path(f"SignBad{n}.lean").write_text(src + f"end {NS}\n")


def descent(rank, bad):
    src = f"""import MathProofs.TomarPencil.SignJump

/-! A decreasing path to a rejected representative for every excluded word. -/
namespace {NS}
open Mixed Cover

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

"""
    for i, g in enumerate(GENERATORS):
        src += f"def gen{i} : Frame :=\n  {frame(g)}\n\ntheorem gen{i}_ok : gen{i}.Ok := by decide +kernel\n\n"
    src += "def reps : List ℕ := [" + ",".join(map(str, bad)) + "]\n\n"
    src += word("depth", rank, 8)
    src += '''def gen (k : ℕ) : Frame := if k%4 = 0 then gen0 else if k%4 = 1 then gen1 else gen2

theorem gen_ok (k) : (gen k).Ok := by
  unfold gen
  split
  · exact gen0_ok
  split
  · exact gen1_ok
  exact gen2_ok

'''
    for i, g in enumerate(GENERATORS):
        src += word(f'lo{i}', [encode(move(decode(w), g, True)) for w in range(256)], 16)
        src += word(f'hi{i}', [encode(move(decode(w*256), g, False)) for w in range(256)], 16)
    src += '''def lo (k : ℕ) := if k%4 = 0 then lo0 else if k%4 = 1 then lo1 else lo2
def hi (k : ℕ) := if k%4 = 0 then hi0 else if k%4 = 1 then hi1 else hi2

def tables (f : Frame) (l h : Word) :=
  every (fun i => (l i == encode (f.signs (decode i))) &&
    (h i == encode (f.change (decode (i * 256))))) 256

theorem tables_ok (k : ℕ) : tables (gen k) (lo k) (hi k) = true := by
  unfold gen lo hi
  split
  · decide +kernel
  split <;> decide +kernel

def nextWord (k w : ℕ) := lo k (w%256) ^^^ hi k (w/256)

theorem next_eq (k w : ℕ) (u : w < 65536) : nextWord k w = jump (gen k) w := by
  have v (i) (p : i < 256) := Eq.mp (Bool.and_eq_true _ _) (every_at (tables_ok k) p)
  unfold nextWord jump
  rw [beq_iff_eq.mp (v (w%256) (by omega)).1,beq_iff_eq.mp (v (w/256) (by omega)).2]

'''

    src += '''def decrease (w : ℕ) :=
  let r := depth w
  if r = 0 then true
  else if r = 1 then reps.contains w
  else
    let j := depth (nextWord r w)
    decide (0 < j ∧ j < r)

'''
    Path("SignDepth.lean").write_text(src + 'end ' + NS + '\n')
    for i in range(16):
        src = f'''import MathProofs.TomarPencil.SignDepth

namespace {NS}
open Cover

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

theorem path{i} : every (fun j => decrease ({4096*i}+j)) 4096 = true := by decide +kernel

end {NS}
'''
        Path(f'SignPath{i}.lean').write_text(src)


def allowed(bad):
    src = ''.join(f'import MathProofs.TomarPencil.SignBad{i}\n' for i in range(12))
    src += ''.join(f'import MathProofs.TomarPencil.SignPath{i}\n' for i in range(16))
    src += f'''
/-! Local rejection. Follow a strictly decreasing positive depth to
an explicitly rejected representative. -/
namespace {NS}
open Cover

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem descending (w : ℕ) (b : w < 65536) : decrease w = true := by
'''
    for i in range(16):
        src += f'''  by_cases h{i} : w < {4096*(i+1)}
  · have e := every_at path{i} (show w - {4096*i} < 4096 by omega)
    rwa [show {4096*i} + (w - {4096*i}) = w by omega] at e
'''
    src += '''  omega

theorem reps_bad : ∀ w ∈ reps, ¬ Possible (decode w) := by
  unfold reps
'''
    for w in bad:
        src += f'  refine List.forall_mem_cons.mpr ⟨bad{w},?_⟩\n'
    src += '''  simp

theorem local_depth (w : ℕ) (b : w < 65536) (p : Possible (decode w)) :
    depth w = 0 := by
  suffices ∀ n w, w < 65536 → Possible (decode w) → depth w = n → n = 0 from this _ w b p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i u v e
    have k := descending i u
    simp only [decrease,e] at k
    split at k
    · assumption
    split at k
    · exact (reps_bad i (List.contains_iff_mem.mp k) v).elim
    have a := of_decide_eq_true k
    rw [next_eq _ _ u,jump_eq] at a
    have m := (Frame.possible (gen_ok n) v).normed
    have l := ih _ a.2 _ (encode_lt _) (by rw [decode_encode]; exact m) rfl
    exact (Nat.ne_of_gt a.1 l).elim

theorem Possible.allowed {S} (p : Possible S) : depth (encode S) = 0 :=
  local_depth _ (encode_lt _) (by rw [decode_encode]; exact p.normed)

end TomarPencil.Uniform.Sign
'''
    Path("SignAllowed.lean").write_text(src)


def generate():
    rank, failed = exclusions()
    entries = list(failed.items())
    for i in range(0, len(entries), 16):
        rejected(i // 16, entries[i:i+16])
    descent(rank, failed)
    allowed(failed)
    return rank
