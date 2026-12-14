#!/usr/bin/env python3
"""Sequential Lean v4.33.1 compiler for K4D12 (native, Neon review pending); K4D13/KGLow/KGen oleans are read-only deps.
Copied from k4d13/tools/compile_k4d13.py with roots changed; same runner (run_low_lean_candidate_v3.sh) and 1000 MiB cap."""

import argparse
import hashlib
import os
import sys
from typing import Dict, List, Optional

sys.path.insert(0, "/workspace/research/STRC6/k4d13/tools")
from gen_setup import write_setup_json  # noqa: E402
from lean_build import build_lean_env, run_lean_once  # noqa: E402
DEFAULT_PROGRESS_MD = "/workspace/research/STRC6/k4d12/BUILD_PROGRESS.md"

SRC_ROOT = "/workspace/research/STRC6/k4d12/src"
K4D13_SRC_ROOT = "/workspace/research/STRC6/k4d13/src"
KGLOW_SRC_ROOT = "/workspace/research/STRC6/kglow/src"
KGEN_SRC_ROOT = "/workspace/research/STRC6/kgen/src"
OLEAN_ROOT = "/tmp/K4D12/olean"
K4D13_OLEAN_ROOT = "/tmp/K4D13/olean"
KGLOW_OLEAN_ROOT = "/tmp/K4D13/kglow_olean"
KGEN_OLEAN_ROOT = "/tmp/K4D13/kgen_olean"
SETUP_ROOT = "/tmp/K4D12/setup"

KGLOW_OLEAN_MANIFEST = "/workspace/research/STRC6/kglow/OLEAN_HASHES_build.sha256"
KGEN_OLEAN_MANIFEST = "/workspace/research/STRC6/kgen/OLEAN_HASHES_build.sha256"

KGEN_REUSED_21: List[str] = [
    "KGen.CCKP43M.Defs_A",
    "KGen.CCKP43M.Defs_B",
    "KGen.CCKP43M.Special_A",
    "KGen.CCKP43M.Special_B",
    "KGen.CCKP43M.PathLemma_A",
    "KGen.CCKP43M.PathLemma_B",
    "KGen.CCKP43M.BipartitePath",
    "KGen.CCKP43M.Claims44_Helpers",
    "KGen.CCKP43M.Claim44",
    "KGen.CCKP43M.Claim45",
    "KGen.CCKP43M.Claim46_Sub1",
    "KGen.CCKP43M.Claim46_Sub2",
    "KGen.CCKP43M.Main",
    "KGen.Defs",
    "KGen.TutteBergeEasy",
    "KGen.TutteBerge",
    "KGen.CycleInterp_Perm",
    "KGen.CycleInterp_Main",
    "KGen.HamAvg",
    "KGen.Step5Bipartite",
    "KGen.UnifiedAccounting",
]

KGLOW_REUSED_38: List[str] = [
    "KGLow.Woodall_List",
    "KGLow.Woodall_BondyPred",
    "KGLow.Woodall_Bondy",
    "KGLow.Woodall_Path",
    "KGLow.Woodall_Gaps",
    "KGLow.Woodall_ExtDeg",
    "KGLow.Woodall_WeakPancyclic",
    "KGLow.Woodall_OpenSeg",
    "KGLow.Woodall_VineCore",
    "KGLow.Woodall_VineExist",
    "KGLow.Woodall_VineMin",
    "KGLow.Woodall_VineAlt",
    "KGLow.Woodall_Vine",
    "KGLow.Woodall_Dirac",
    "KGLow.Woodall_Thm4",
    "KGLow.Staircase_Arith",
    "KGLow.Step5Bipartite_Sharp",
    "KGLow.No3T_Compl",
    "KGLow.No3T_Accounting",
    "KGLow.Staircase_Expand",
    "KGLow.Staircase_Realize",
    "KGLow.Staircase_Ham",
    "KGLow.Staircase_Case2Lower",
    "KGLow.Staircase_Case2a",
    "KGLow.Staircase_Case2b",
    "KGLow.Staircase_Case2",
    "KGLow.Staircase_Refute",
    "KGLow.CliquePaddedWoodall_Core",
    "KGLow.CliquePaddedWoodall",
    "KGLow.LargeT_CPW",
    "KGLow.Main_Parametric",
    "KGLow.K4_PathSplit",
    "KGLow.K4_PathFree",
    "KGLow.K4_P7Free",
    "KGLow.K4_KST_N15",
    "KGLow.Main",
    "KGLow.Sanity_HairyK",
    "KGLow.StabilityUnique_Iso",
]


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def mod_to_src(mod: str, src_root: str) -> str:
    return os.path.join(src_root, mod.replace(".", "/") + ".lean")


def mod_to_olean(mod: str, olean_root: str) -> str:
    return os.path.join(olean_root, mod.replace(".", "/") + ".olean")


def detect_is_module(src_path: str) -> bool:
    with open(src_path, "r", encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("--"):
                continue
            return s == "module"
    return False


def _load_normalized_manifest(manifest_path: str) -> Dict[str, str]:
    """Load sha256 manifest keyed by normalized module path (`KGen/...` or `KGLow/...`)."""
    out: Dict[str, str] = {}
    with open(manifest_path, "r", encoding="utf-8") as f:
        for raw in f:
            line = raw.strip()
            if not line:
                continue
            digest, rel = line.split(None, 1)
            for prefix in ("kgen_olean/", "kglow_olean/", "olean/"):
                if rel.startswith(prefix):
                    rel = rel[len(prefix) :]
                    break
            out[rel] = digest
    return out


def verify_upstream_parity(
    kgen_olean_root: str = KGEN_OLEAN_ROOT,
    kglow_olean_root: str = KGLOW_OLEAN_ROOT,
) -> None:
    """Assert bit-for-bit .olean SHA-256 parity over the 21 KGen + 38 KGLow subsets. (The 13 K4D13 oleans are checked by
    tools/verify_upstream.py, which replay.sh runs first: all 72 upstream oleans; Neon #244 MINOR-6.)"""
    kglow_man = _load_normalized_manifest(KGLOW_OLEAN_MANIFEST)
    kgen_man = _load_normalized_manifest(KGEN_OLEAN_MANIFEST)

    for mod in KGEN_REUSED_21:
        rel = mod.replace(".", "/") + ".olean"
        p = os.path.join(kgen_olean_root, rel)
        if not os.path.exists(p):
            raise RuntimeError(f"Missing KGen olean: {p}")
        actual = sha256_file(p)
        exp_kglow = kglow_man.get(rel)
        exp_kgen = kgen_man.get(rel)
        if actual != exp_kglow or actual != exp_kgen:
            raise RuntimeError(
                f"KGen olean parity mismatch for {rel}: actual={actual} "
                f"kglow_manifest={exp_kglow} kgen_manifest={exp_kgen}"
            )

    for mod in KGLOW_REUSED_38:
        rel = mod.replace(".", "/") + ".olean"
        p = os.path.join(kglow_olean_root, rel)
        if not os.path.exists(p):
            raise RuntimeError(f"Missing KGLow olean: {p}")
        actual = sha256_file(p)
        exp_kglow = kglow_man.get(rel)
        if actual != exp_kglow:
            raise RuntimeError(
                f"KGLow olean parity mismatch for {rel}: actual={actual} "
                f"kglow_manifest={exp_kglow}"
            )

    print(
        f"[PASS] Upstream olean parity: {len(KGEN_REUSED_21)}/{len(KGEN_REUSED_21)} KGen + "
        f"{len(KGLOW_REUSED_38)}/{len(KGLOW_REUSED_38)} KGLow match bit-for-bit."
    )


def compile_module(
    mod: str,
    need_anon: int = 600,
    phase: str = "Build",
    src_root: Optional[str] = None,
    extra_src_roots: Optional[List[str]] = None,
    olean_root: Optional[str] = None,
    extra_olean_dirs: Optional[List[str]] = None,
    setup_root: str = SETUP_ROOT,
    progress_md: str = DEFAULT_PROGRESS_MD,
    emit_olean: bool = True,
    max_vmhwm_mib: float = 1000.0,
    src_override: str = "",
) -> dict:
    is_kgen = mod.startswith("KGen.")
    is_kglow = mod.startswith("KGLow.")

    eff_src_root = src_root or (
        KGEN_SRC_ROOT if is_kgen else (KGLOW_SRC_ROOT if is_kglow else SRC_ROOT)
    )
    eff_olean_root = olean_root or (
        KGEN_OLEAN_ROOT if is_kgen else (KGLOW_OLEAN_ROOT if is_kglow else OLEAN_ROOT)
    )
    eff_extra_oleans = (
        list(extra_olean_dirs)
        if extra_olean_dirs is not None
        else (
            [KGEN_OLEAN_ROOT]
            if is_kgen
            else (
                [KGLOW_OLEAN_ROOT, KGEN_OLEAN_ROOT]
                if is_kglow
                else [OLEAN_ROOT, K4D13_OLEAN_ROOT, KGLOW_OLEAN_ROOT, KGEN_OLEAN_ROOT]
            )
        )
    )
    eff_src_roots = (
        list(extra_src_roots)
        if extra_src_roots is not None
        else (
            [KGEN_SRC_ROOT]
            if is_kgen
            else (
                [KGLOW_SRC_ROOT, KGEN_SRC_ROOT]
                if is_kglow
                else [SRC_ROOT, K4D13_SRC_ROOT, KGLOW_SRC_ROOT, KGEN_SRC_ROOT]
            )
        )
    )

    src_path = src_override or mod_to_src(mod, eff_src_root)
    if not os.path.exists(src_path):
        raise FileNotFoundError(src_path)
    os.makedirs(eff_olean_root, exist_ok=True)
    os.makedirs(setup_root, exist_ok=True)

    with open("/tmp/mlp.txt", "r", encoding="utf-8") as f:
        mlp_roots = [p for p in f.read().strip().split(":") if p]
    olean_roots = eff_extra_oleans + mlp_roots

    is_mod = detect_is_module(src_path)
    setup_path = os.path.join(setup_root, mod.replace(".", "_") + ".setup.json")
    n_arts = write_setup_json(
        src_path,
        mod,
        setup_path,
        olean_roots=olean_roots,
        src_roots=eff_src_roots,
        is_module=is_mod,
    )

    lean_args: List[str] = [
        "-j1",
        "-M",
        "1400",
        "-s",
        "65536",
        "-DElab.async=false",
        f"--setup={setup_path}",
        "-R",
        eff_src_root,
    ]
    olean_path = ""
    if emit_olean:
        olean_path = mod_to_olean(mod, eff_olean_root)
        os.makedirs(os.path.dirname(olean_path), exist_ok=True)
        lean_args.extend(["-o", olean_path])
    lean_args.append(src_path)

    env = build_lean_env(eff_extra_oleans)
    res = run_lean_once(
        need_anon=need_anon,
        lean_args=lean_args,
        target_lean=src_path,
        env=env,
        phase=phase,
        job_label=mod,
        progress_md=progress_md,
        max_vmhwm_mib=max_vmhwm_mib,
    )
    res["mod"] = mod
    res["import_arts"] = n_arts
    res["olean_sha256"] = (
        sha256_file(olean_path)
        if emit_olean and res["rc"] == 0 and os.path.exists(olean_path)
        else ""
    )
    return res


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("mods", nargs="*")
    ap.add_argument("--kgen-deps", action="store_true", help="Compile the 21 reused KGen modules")
    ap.add_argument("--kglow-deps", action="store_true", help="Compile the 38 reused KGLow modules")
    ap.add_argument("--verify-upstream-parity", action="store_true", help="Check parity of 21 KGen + 38 KGLow oleans")
    ap.add_argument("--need", type=int, default=600)
    ap.add_argument("--phase", default="Build")
    ap.add_argument("--src-root", default="")
    ap.add_argument("--extra-src-root", action="append", default=None)
    ap.add_argument("--olean-root", default="")
    ap.add_argument("--extra-olean-dir", action="append", default=None)
    ap.add_argument("--setup-root", default=SETUP_ROOT)
    ap.add_argument("--progress-md", default=DEFAULT_PROGRESS_MD)
    ap.add_argument("--no-olean", action="store_true")
    ap.add_argument("--src-override", default="")
    args = ap.parse_args()

    mods: List[str] = []
    if args.kgen_deps:
        mods.extend(KGEN_REUSED_21)
    if args.kglow_deps:
        mods.extend(KGLOW_REUSED_38)
    mods.extend(args.mods)

    if not mods and not args.verify_upstream_parity:
        raise SystemExit("Specify module names, --kgen-deps, --kglow-deps, or --verify-upstream-parity")
    if args.src_override and len(mods) != 1:
        raise SystemExit("--src-override requires a single module")

    for mod in mods:
        res = compile_module(
            mod,
            need_anon=args.need,
            phase=args.phase,
            src_root=args.src_root or None,
            extra_src_roots=args.extra_src_root,
            olean_root=args.olean_root or None,
            extra_olean_dirs=args.extra_olean_dir,
            setup_root=args.setup_root,
            progress_md=args.progress_md,
            emit_olean=not args.no_olean,
            src_override=args.src_override,
        )
        print(
            f"[{mod}] rc={res['rc']} wall={res['wall_s']}s "
            f"VmHWM={res['vmhwm_mib']}MiB ru_maxrss={res['ru_maxrss_mib']}MiB "
            f"pass={res['pass_mib']}MiB smaps={res['smaps']} "
            f"arts={res['import_arts']} sha={res['olean_sha256'][:12]}"
        )
        if res["stdout"].strip():
            print("STDOUT:\n" + res["stdout"].strip())
        if res["stderr"].strip():
            print("STDERR:\n" + res["stderr"].strip())
        if res["rc"] != 0:
            sys.exit(res["rc"])
        if res["over_1000_mib"]:
            print(f"OVER_1000MIB on {mod}: {res['pass_mib']} MiB", file=sys.stderr)
            sys.exit(2)

    if args.verify_upstream_parity:
        verify_upstream_parity()


if __name__ == "__main__":
    main()
