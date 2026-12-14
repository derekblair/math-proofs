#!/usr/bin/env python3
"""Sequential Lean v4.33.1 compiler for D6SAT modules using --setup JSON and strict VmHWM <= 1000 MB."""

import argparse
import os
import sys
from typing import List

sys.path.insert(0, "/workspace/research/STRC6/d6sat/tools")
from gen_setup import write_setup_json
from lean_build import build_lean_env, run_lean_once

SRC_ROOT = "/workspace/research/STRC6/d6sat/src"
OLEAN_ROOT = "/tmp/D6SAT/olean"
SETUP_ROOT = "/tmp/D6SAT/setup"


def mod_to_src(mod: str, src_root: str = SRC_ROOT) -> str:
    return os.path.join(src_root, mod.replace(".", "/") + ".lean")


def mod_to_olean(mod: str, olean_root: str = OLEAN_ROOT) -> str:
    return os.path.join(olean_root, mod.replace(".", "/") + ".olean")


def detect_is_module(src_path: str) -> bool:
    with open(src_path, "r", encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("--"):
                continue
            return s == "module"
    return False


def compile_module(
    mod: str,
    need_anon: int = 600,
    phase: str = "Phase1A",
    src_root: str = SRC_ROOT,
    olean_root: str = OLEAN_ROOT,
    setup_root: str = SETUP_ROOT,
    observe_smaps: bool = True,
    emit_olean: bool = True,
    max_vmhwm_mb: int = 1000,
) -> dict:
    src_path = mod_to_src(mod, src_root)
    if not os.path.exists(src_path):
        raise FileNotFoundError(src_path)
    os.makedirs(olean_root, exist_ok=True)
    os.makedirs(setup_root, exist_ok=True)

    with open("/tmp/mlp.txt", "r", encoding="utf-8") as f:
        mlp_roots = [p for p in f.read().strip().split(":") if p]
    olean_roots = [olean_root] + mlp_roots

    is_mod = detect_is_module(src_path)
    setup_path = os.path.join(setup_root, mod.replace(".", "_") + ".setup.json")
    n_arts = write_setup_json(
        src_path,
        mod,
        setup_path,
        olean_roots=olean_roots,
        src_roots=[src_root],
        is_module=is_mod,
    )

    lean_args: List[str] = [
        f"--setup={setup_path}",
        "-j1", "-M", "1400", "-s", "65536", "-DElab.async=false",
        "-R", src_root,
    ]
    if emit_olean:
        olean_path = mod_to_olean(mod, olean_root)
        os.makedirs(os.path.dirname(olean_path), exist_ok=True)
        lean_args.extend(["-o", olean_path])
    lean_args.append(src_path)

    env = build_lean_env([olean_root])
    res = run_lean_once(
        need_anon,
        lean_args,
        src_path,
        env,
        phase,
        mod,
        observe_smaps=observe_smaps,
    )
    hwm = res["vmhwm_mb"]
    anon = res["anon_mb"]
    smaps = res["smaps"]
    print(
        f"[{phase}] {mod} (isModule={is_mod}, arts={n_arts}): "
        f"rc={res['rc']} wall={res['wall_s']}s VmHWM={hwm}MB Anon+Shmem={anon}MB smaps={smaps}",
        flush=True,
    )
    if res["rc"] != 0:
        if res["stdout"]:
            print("--- stdout ---\n" + res["stdout"], flush=True)
        if res["stderr"]:
            print("--- stderr ---\n" + res["stderr"], flush=True)
        raise SystemExit(f"Lean compile failed for {mod} (rc={res['rc']})")
    if res["over_1gb"] or (hwm is not None and hwm > max_vmhwm_mb):
        raise SystemExit(
            f"VmHWM exceeded {max_vmhwm_mb} MB on {mod}: VmHWM={hwm}MB ({res['vmhwm_line']})"
        )
    return res


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("modules", nargs="+")
    ap.add_argument("--need", type=int, default=600)
    ap.add_argument("--phase", default="Phase1A")
    ap.add_argument("--src-root", default=SRC_ROOT)
    ap.add_argument("--olean-root", default=OLEAN_ROOT)
    ap.add_argument("--setup-root", default=SETUP_ROOT)
    ap.add_argument("--no-olean", action="store_true")
    args = ap.parse_args()

    for mod in args.modules:
        compile_module(
            mod,
            need_anon=args.need,
            phase=args.phase,
            src_root=args.src_root,
            olean_root=args.olean_root,
            setup_root=args.setup_root,
            emit_olean=not args.no_olean,
        )


if __name__ == "__main__":
    main()
