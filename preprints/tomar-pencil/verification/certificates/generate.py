"""Regenerate the numerical modules for the Tomar pencil uniform proofs."""

import argparse
import os
from pathlib import Path
from tempfile import TemporaryDirectory

import covers
import cycles
import local_tests
import offsets


def assemble():
    src = "".join(f"import MathProofs.TomarPencil.SignCycle{i}\n" for i in range(16))
    src += """import MathProofs.TomarPencil.SignPool

/-! Every normalized candidate has the all-positive sign pattern. -/
namespace TomarPencil.Uniform.Sign

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

theorem cleared : ∀ a ∈ List.range 512, Cleared a := by
  change ∀ a ∈ [""" + ",".join(map(str, range(512))) + """], Cleared a
"""
    for i in range(512):
        src += f"  refine List.forall_mem_cons.mpr ⟨slice{i},?_⟩\n"
    src += """  simp

theorem white {S : Paint} (h : Candidate S) (s : ∀ p, S p 0 = false) :
    ∀ p d, S p d = false := by
  let a := rowId S 0
  let b := rowId S 1
  let c := rowId S 2
  have t : triple a b c = S := unpack_rows S s
  have u := row_bound S 0
  have v := row_bound S 1
  have w := row_bound S 2
  have e := cleared a (List.mem_range.mpr u) b c u v w (by rwa [t])
  have f := (coded (c := c) u v).trans t
  have g := pool_ok _ e (by rwa [f])
  change array (code a b c) = S at f
  rw [g] at f
  rw [← f]
  decide

end TomarPencil.Uniform.Sign
"""
    Path("SignWhite.lean").write_text(src)


def generate(directory):
    start = Path.cwd()
    try:
        os.chdir(directory)
        covers.generate()
        ranks = local_tests.generate()
        survivors = cycles.generate(ranks)
        offsets.generate(survivors)
        assemble()
    finally:
        os.chdir(start)
    modules = sorted(directory.glob("*.lean"))
    assert len(modules) == 79
    return modules


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true", help="compare with the checked-in modules")
    mode.add_argument("--output", type=Path, help="write the modules into a new directory")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    if args.output:
        args.output.mkdir()
        print(f"Wrote {len(generate(args.output))} modules to {args.output}")
        return
    root = Path(__file__).resolve().parents[4]
    target = root / "lean/MathProofs/TomarPencil"
    with TemporaryDirectory() as directory:
        files = generate(Path(directory))
        changed = [p.name for p in files if (target / p.name).read_bytes() != p.read_bytes()]
        if changed:
            raise SystemExit(f"Different certificates in {', '.join(changed)}")
        print(f"All {len(files)} generated modules match byte for byte.")


if __name__ == "__main__":
    main()
