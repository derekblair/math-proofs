"""Serial, restartable report compilation and staged declaration audits.

Use a new private directory outside the checkout, then --resume with the
same directory after an interruption. --milestones also audits growing
certificate prefixes and the positive sum before the final clocks.
Repeated --prefix N arguments insert earlier audits before the first certificate group.
--counts-first instead audits the bit total and exact clocks before
unrelated imports. Here prefixes must precede the prerequisite audit.
--defer-batches keeps the bit counts last and audits the largest
remaining prefix before each of the visit and tail checks. Prefixes
then come before both additional audits. --grid-last checks the groups
and positive sum immediately after the first of these additional audits.
Requires an installed compiler and prebuilt pinned dependencies.
No Lake calls, package updates, kernel
replay or controller execution. See check-machine.py for the other phases.
"""
from argparse import ArgumentParser
from contextlib import contextmanager
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import socket
import subprocess
from tempfile import mkdtemp
from time import monotonic

from check_clock_lean import (DRIVER, count_stages, counts_first_scopes, deferred_scopes,
                              grid_last_scopes, prefix_stages, scope)


LEAN = DRIVER["LEAN"]


def memory_mb(host):
    return 49152 if host.split(".")[0] == "bakkie" else 24576


FLAGS = [f"-M{memory_mb(socket.gethostname())}", "-j2", "--trust=0", "-DwarningAsError=true"]


def cgroup_limit(membership, root):
    """The tightest memory.max on this cgroup v2 path, in bytes."""
    limits = []
    for row in membership.splitlines():
        if not row.startswith("0::/"):
            continue
        path = root / row[4:]
        if ".." in path.parts or not path.is_relative_to(root):
            raise ValueError("invalid cgroup path")
        while path != root:
            value = (path / "memory.max").read_text().strip()
            if value != "max":
                limits.append(int(value))
            path = path.parent
    return min(limits, default=None)


def guard():
    host = socket.gethostname().split(".")[0]
    if host in ("bakkie", "nibbles"):
        cap = memory_mb(host)
        limit = cgroup_limit(Path("/proc/self/cgroup").read_text(), Path("/sys/fs/cgroup"))
        if limit is not None and limit < cap*1024**2:
            raise RuntimeError(f"cgroup limit {limit} bytes is below -M{cap}")
    if host == "nibbles":
        mem = {k.rstrip(":"): int(v) for k, v, *_ in
               (line.split() for line in Path("/proc/meminfo").read_text().splitlines())}
        if mem["MemTotal"] < 2*24576*1024 or mem["MemAvailable"] < (24576+4096)*1024:
            raise RuntimeError("insufficient physical or available RAM for -M24576")


@contextmanager
def lock(root):
    """One queue per worktree. Keep the lock in a surviving compiler child."""
    fd = os.open(root, os.O_DIRECTORY | os.O_RDONLY)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        yield fd
    finally:
        os.close(fd)


def digest(path):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"missing or linked file {path}")
    return sha256(path.read_bytes()).hexdigest()


def encoded(data):
    return (json.dumps(data, sort_keys=True, indent=2)+"\n").encode()


def dependencies(root):
    packages = {}
    for pkg in json.loads((LEAN / "lake-manifest.json").read_text())["packages"]:
        checkout = (root / pkg["name"]).resolve(strict=True)
        if DRIVER["git_head"](checkout) != pkg["rev"] or subprocess.check_output(
                ["git", "--no-optional-locks", "status", "--porcelain", "--untracked-files=no"],
                cwd=checkout):
            raise ValueError(f"modified or unpinned dependency {checkout}")
        lib = checkout / ".lake/build/lib/lean"
        if pkg["name"] == "mathlib" and not (lib / "Mathlib.olean").is_file():
            raise ValueError("missing prebuilt Mathlib")
        packages[pkg["name"]] = {"rev": pkg["rev"], "lib": str(lib)}
    return packages


def snapshot(compiler, root):
    state = DRIVER["source_state"]()
    state.update(flags=FLAGS, compiler=str(compiler), executable=digest(compiler),
                 queue=digest(Path(__file__)), packages=dependencies(root))
    return state


def run(command, env, out, fd):
    guard()
    start = monotonic()
    with (out / "lean.log").open("xb") as log:
        with subprocess.Popen(command, cwd=out, env=env, stdout=log, stderr=subprocess.STDOUT,
                              pass_fds=(fd,)) as proc:
            metrics = DRIVER["collect_usage"](proc, start)
    (out / "run.json").write_bytes(encoded(dict(command=command, exit=proc.returncode,
                                                seconds=monotonic()-start, resources=metrics)))
    if proc.returncode:
        raise subprocess.CalledProcessError(proc.returncode, command)


class Continuity:
    """Repeated audits must agree on previous owners and named dependencies."""

    def __init__(self):
        self.modules = set()
        self.companions = set()
        self.dependencies = {}
        self.owned = {}

    def local(self, path, output):
        rows = DRIVER["check_module_log"](path, output)
        if rows:
            # Seed the same comparison used between successive audits.
            # Private proofs have Owned rows but no public driver requests.
            names = DRIVER["source_owners"]([path])
            for name, raw in rows:
                deps = frozenset(a.strip() for a in raw.split(",") if a.strip())
                self.owned[name] = (*names[name], deps)
                if not name.startswith("_private."):
                    self.dependencies[name] = deps
        return len(rows)

    def check(self, audit, output):
        companions = audit.check(output, self.owned)
        if {pair for pair in companions if pair[0] in self.modules} != self.companions:
            raise ValueError("changed recursive companions")
        dependencies = {name: {a.strip() for a in deps.split(",") if a.strip()}
                        for name, deps in DRIVER["axiom_rows"](output)}
        if any(dependencies.get(name) != deps for name, deps in self.dependencies.items()):
            raise ValueError("changed named dependencies")
        self.modules = {p.stem for p in audit.files}
        self.companions = companions
        self.dependencies = dependencies


def receipt(folder, name, chain, command, audit, continuity):
    """Bind each successful step to its ordered predecessors and exact outputs."""
    if folder.is_symlink() or not folder.is_dir():
        raise ValueError(f"invalid receipt directory {folder}")
    log = folder / "lean.log"
    meta = folder / "run.json"
    record = dict(previous=chain, name=name, log=digest(log), run=digest(meta))
    status = json.loads(meta.read_bytes())
    if status["exit"] != 0 or status["command"] != command:
        raise ValueError(f"failed or mismatched invocation {name}")
    output = log.read_text()
    if audit is None:
        record["local_reports"] = continuity.local(Path(command[-1]), output)
        record["object"] = DRIVER["object_digest"](folder, name)
    else:
        continuity.check(audit, output)
    return encoded(record)


def queue(work, stages, state, env, fd, *, resume=False):
    """Publish a receipt directory only after success. Never import from a failed attempt."""
    inputs = encoded(state)
    if not resume:
        work.mkdir(mode=0o700)
        (work / "inputs.json").write_bytes(inputs)
        (work / "done").mkdir()
    done = work / "done"
    if (work.is_symlink() or done.is_symlink() or not done.is_dir()
            or (work / "inputs.json").read_bytes() != inputs):
        raise ValueError("changed inputs or invalid queue directory")
    # A new search path contains only hard links from validated receipts.
    search = Path(mkdtemp(dir=work, prefix="lib-"))
    deps = [pkg["lib"] for pkg in state["packages"].values()]
    env = {**env, "LEAN_PATH": os.pathsep.join([str(search), *deps])}
    chain = sha256(inputs).hexdigest()
    prefix, steps = [], []
    for name, audit in stages:
        if audit.files[:len(prefix)] != prefix:
            raise ValueError("audit stages do not share a build prefix")
        steps.extend((f.stem, f, None) for f in audit.files[len(prefix):])
        steps.append((name, None, audit))
        prefix = audit.files
    ready = {p.name for p in done.iterdir()}
    names = [name for name, _, _ in steps]
    if len(set(names)) != len(names) or set(names[:len(ready)]) != ready:
        raise ValueError("stored receipts are not a contiguous prefix")
    objects = {}
    continuity = Continuity()

    def verify_objects():
        if {p.name for p in search.iterdir()} != {f"{n}.olean" for n in objects}:
            raise ValueError("unexpected object in search directory")
        for module, expected in objects.items():
            if DRIVER["object_digest"](search, module) != expected:
                raise ValueError(f"changed object {module}")

    for i, (name, source, audit) in enumerate(steps, 1):
        dest = done / name
        new = name not in ready
        folder = Path(mkdtemp(dir=work, prefix=f"try-{name}-")) if new else dest
        command = [state["compiler"], *state["flags"]]
        if audit is None:
            expected = state["sources"][str(source.relative_to(LEAN.parent))]
            if digest(source) != expected:
                raise ValueError(f"changed input {name}")
            command += [f"--root={source.parent}", "-o", f"{name}.olean", str(source)]
        else:
            verify_objects()
            source = folder / f"{name}.lean"
            if new:
                source.write_text(audit.source)
            if source.read_text() != audit.source:
                raise ValueError(f"changed audit source {name}")
            command += ["--root=.", source.name]
        if new:
            print(f"{i}/{len(steps)} building {name} in {folder}", flush=True)
            run(command, env, folder, fd)
        if audit is None and digest(source) != expected:
            raise ValueError(f"changed input {name}")
        if audit is not None:
            verify_objects()
            if source.read_text() != audit.source:
                raise ValueError(f"changed audit source {name}")
        data = receipt(folder, name, chain, command, audit, continuity)
        if new:
            (folder / "receipt.json").write_bytes(data)
            folder.rename(dest)
        elif (dest / "receipt.json").read_bytes() != data:
            raise ValueError(f"changed receipt {name}")
        chain = sha256(data).hexdigest()
        if audit is None:
            os.link(dest / f"{name}.olean", search / f"{name}.olean")
            objects[name] = json.loads(data)["object"]
        else:
            print(f"{name} matched through {chain}", audit.subtotal, flush=True)
    return chain


def audit_stages(milestones, prefixes=(), *, counts_first=False, defer_batches=False, grid_last=False):
    if sum((counts_first, defer_batches, grid_last)) > 1:
        raise ValueError("choose only one audit order")
    if counts_first:
        early, exact, full = counts_first_scopes()
    elif grid_last:
        early, after_visits, full = grid_last_scopes()
    elif defer_batches:
        before, after_visits, early, full = deferred_scopes()
    else:
        early, full = scope([], stage="independent"), scope([], stage="complete")
    first = before if defer_batches else early
    stages = [(f"PrefixAudit{len(a.files)}", a) for a in prefix_stages(first, prefixes)]
    if defer_batches:
        stages.extend([("BeforeBatchesAudit", before), ("BeforeTailsAudit", after_visits)])
    first_name = "PrerequisiteAudit" if counts_first else "IndependentAudit"
    stages.append(("BeforeBatchesAudit" if grid_last else first_name, early))
    if milestones or counts_first or grid_last:
        points = [1, 2, 4, 8, 16, 32, 64, "positive"] if milestones else ["positive"]
        audits = count_stages(early, exact if counts_first else full, points,
                              counts_first=counts_first, grid_last=grid_last)
        stages.extend((f"CountAudit{n}", audit) for n, audit in zip(points, audits, strict=True))
    if grid_last:
        stages.append(("BeforeTailsAudit", after_visits))
    if counts_first:
        stages.append(("ExactAudit", exact))
    stages.append(("CompleteAudit", full))
    return stages


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("--compiler", type=Path, required=True, help="installed Lean binary")
    parser.add_argument("--packages", type=Path, default=LEAN / ".lake/packages")
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--milestones", action="store_true")
    order = parser.add_mutually_exclusive_group()
    order.add_argument("--counts-first", action="store_true", help="prioritize the bit total and exact clocks")
    order.add_argument("--defer-batches", action="store_true", help="audit unrelated work before grid checks")
    order.add_argument("--grid-last", action="store_true", help="check all independent counts before visits")
    parser.add_argument("--prefix", type=int, action="append", default=[], metavar="N",
                        help="insert an earlier audit after N modules (repeat in increasing order)")
    args = parser.parse_args()
    compiler = args.compiler.resolve(strict=True)
    if not (compiler.parent.parent / "lib/lean/Init.olean").is_file():
        parser.error("specify the installed compiler directly, outside the elan shims")
    work = args.work.absolute()
    if work.resolve().is_relative_to(LEAN.parent):
        parser.error("use private scratch outside the checkout")
    with lock(LEAN) as fd:
        guard()
        state = snapshot(compiler, args.packages)
        env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "ELAN_"))}
        version = subprocess.check_output([compiler, *FLAGS, "--version"], text=True, env=env,
                                          cwd=LEAN, pass_fds=(fd,)).strip()
        pin = (LEAN / "lean-toolchain").read_text().strip().split(":v")[-1]
        if not version.startswith(f"Lean (version {pin},"):
            raise ValueError(f"wrong compiler version {version}")
        stages = audit_stages(args.milestones, args.prefix, counts_first=args.counts_first,
                              defer_batches=args.defer_batches, grid_last=args.grid_last)
        inputs = dict(state, version=version, milestones=args.milestones, prefixes=args.prefix)
        if args.counts_first:
            inputs["counts_first"] = True
        if args.defer_batches:
            inputs["defer_batches"] = True
        if args.grid_last:
            inputs["grid_last"] = True
        chain = queue(work, stages, inputs, env, fd, resume=args.resume)
        if snapshot(compiler, args.packages) != state:
            raise ValueError("inputs changed during the audit")
        print("Completed all selected declaration audits", chain)


if __name__ == "__main__":
    main()
