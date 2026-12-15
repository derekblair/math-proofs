#!/usr/bin/env python3
"""Generate Lean v4.33.1 --setup JSON omitting .olean.private and .olean.server."""

import argparse
import json
import os
import re
from pathlib import Path
from typing import Dict, List, Set, Tuple

IMP_RE = re.compile(
    r"^\s*(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.'«»]+)\s*$"
)


def parse_lean_imports(path: str) -> List[str]:
    """Extract direct imports from a .lean module header without scanning the body."""
    imports: List[str] = []
    prelude = False
    depth = 0
    with open(path, "r", encoding="utf-8", errors="replace") as f:
        for raw_line in f:
            i = 0
            n = len(raw_line)
            out_chars: List[str] = []
            while i < n:
                if depth == 0:
                    if raw_line[i : i + 2] == "/-":
                        depth += 1
                        i += 2
                        continue
                    if raw_line[i : i + 2] == "--":
                        break
                    out_chars.append(raw_line[i])
                    i += 1
                else:
                    if raw_line[i : i + 2] == "/-":
                        depth += 1
                        i += 2
                    elif raw_line[i : i + 2] == "-/":
                        depth -= 1
                        i += 2
                    else:
                        i += 1
            if depth > 0 and not out_chars:
                continue
            s = "".join(out_chars).strip()
            if not s:
                continue
            if s in ("module", "public", "section"):
                if s == "module":
                    continue
                break
            if s == "prelude":
                prelude = True
                continue
            m = IMP_RE.match(s)
            if m:
                imports.append(m.group(1))
            else:
                break
    if not prelude:
        imports.append("Init")
    return imports


def source_roots_for_olean(root: str) -> List[str]:
    """Find sources by the artifact layout, independent of the toolchain owner.

    Resolve links before inspecting the layout: LEAN_PATH may name a symlink to
    a toolchain or a Lake build directory. Core artifacts live in lib/lean,
    with Init/Lean/Std sources in src/lean and Lake sources in src/lean/lake.
    """
    path = Path(root).resolve()
    if path.parts[-4:] == (".lake", "build", "lib", "lean"):
        return [str(path.parents[3])]
    if path.parts[-2:] == ("lib", "lean"):
        source = path.parents[1] / "src" / "lean"
        return [str(source), str(source / "lake")]
    return []


def discover_modules(
    olean_roots: List[str], src_roots: List[str]
) -> Tuple[Dict[str, List[List[str]]], Dict[str, str]]:
    """Index .olean artifacts (without .server/.private) and .lean sources."""
    arts: Dict[str, List[List[str]]] = {}
    lean_srcs: Dict[str, str] = {}

    for root in olean_roots:
        if not os.path.isdir(root):
            continue
        extra_src_cands = source_roots_for_olean(root)

        for r, _, fs in os.walk(root):
            for fn in fs:
                if not fn.endswith(".olean"):
                    continue
                olean_p = os.path.join(r, fn)
                rel = os.path.relpath(olean_p, root)[:-6]
                mod = rel.replace("/", ".")
                if mod not in arts:
                    ir_sig = os.path.join(r, fn[:-6] + ".ir.sig")
                    ir_bin = os.path.join(r, fn[:-6] + ".ir")
                    if os.path.exists(ir_sig) and os.path.exists(ir_bin):
                        arts[mod] = [[olean_p], [ir_sig, ir_bin]]
                    elif os.path.exists(ir_sig):
                        arts[mod] = [[olean_p], [ir_sig]]
                    else:
                        arts[mod] = [[olean_p]]
                if mod not in lean_srcs:
                    for sc in src_roots + extra_src_cands:
                        cand = os.path.join(sc, rel + ".lean")
                        if os.path.exists(cand):
                            lean_srcs[mod] = cand
                            break

    for sc in src_roots:
        if not os.path.isdir(sc):
            continue
        for r, _, fs in os.walk(sc):
            for fn in fs:
                if fn.endswith(".lean"):
                    p = os.path.join(r, fn)
                    rel = os.path.relpath(p, sc)[:-5]
                    mod = rel.replace("/", ".")
                    lean_srcs.setdefault(mod, p)

    return arts, lean_srcs


def compute_closure(
    target_lean: str,
    lean_srcs: Dict[str, str],
) -> Set[str]:
    """Compute transitive import closure of target_lean."""
    seen: Set[str] = set()
    stack = parse_lean_imports(target_lean)
    while stack:
        mod = stack.pop()
        if mod in seen:
            continue
        seen.add(mod)
        src = lean_srcs.get(mod)
        if src and os.path.exists(src):
            stack.extend(parse_lean_imports(src))
    return seen


def write_setup_json(
    target_lean: str,
    mod_name: str,
    out_json: str,
    olean_roots: List[str],
    src_roots: List[str],
    is_module: bool = True,
) -> int:
    arts, lean_srcs = discover_modules(olean_roots, src_roots)
    closure = compute_closure(target_lean, lean_srcs)
    import_arts: Dict[str, List[List[str]]] = {}
    for mod in sorted(closure):
        if mod in arts:
            import_arts[mod] = arts[mod]
    payload = {
        "name": mod_name,
        "isModule": is_module,
        "importArts": import_arts,
        "dynlibs": [],
        "plugins": [],
        "options": {},
    }
    os.makedirs(os.path.dirname(os.path.abspath(out_json)), exist_ok=True)
    with open(out_json, "w", encoding="utf-8") as f:
        json.dump(payload, f)
    return len(import_arts)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--file", required=True)
    ap.add_argument("--mod", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--mlp", default="/tmp/mlp.txt")
    ap.add_argument("--extra-olean-dir", action="append", default=[])
    ap.add_argument("--src-root", action="append", default=[])
    ap.add_argument("--plain", action="store_true")
    args = ap.parse_args()

    with open(args.mlp, "r", encoding="utf-8") as f:
        mlp_roots = [p for p in f.read().strip().split(":") if p]
    olean_roots = args.extra_olean_dir + mlp_roots
    count = write_setup_json(
        args.file,
        args.mod,
        args.out,
        olean_roots=olean_roots,
        src_roots=args.src_root,
        is_module=not args.plain,
    )
    print(f"wrote {args.out} ({count} importArts)")


if __name__ == "__main__":
    main()
