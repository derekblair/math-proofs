#!/usr/bin/env python3
# K4D10 copy of LRATK/gen_lratk2.py; FIX (2026-12-01): unsharded DB0_Proof uses ClauseDB.beq (fuel+1), because
# Trie4.ofOptList fuel builds depth fuel+1 and ClauseDB.beq f rejects nodes at depth f (completeness bug only).
"""LRATK2 converter: DIMACS CNF + LRAT (RUP-only) -> kernel-reducible Lean 4 LRATK2 file.

Implements M5 optimizations:
  - O1: Backward-cone LRAT trimming + compact ID renumbering + core-only DB0 + packed CNF checks.
  - O2: Separated `adds_j` (`checkChunkAdds` / `decodeAdds`), avoiding hint re-decoding across chunks/snaps.
  - O3: Live-clause-only snapshots verified via `ClauseDB.isSubset` (`dbSound_of_isSubset`).
"""

import argparse
import hashlib
import os
import sys
from typing import Dict, List, Optional, Set, Tuple


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def encode_lit(x: int) -> int:
    if x > 0:
        return 2 * x
    if x < 0:
        return 2 * (-x) + 1
    raise ValueError("Literal 0 encountered inside clause")


def neg_lit(l: int) -> int:
    return l + 1 if (l % 2 == 0) else l - 1


def parse_dimacs(path: str) -> Tuple[List[List[int]], int, Optional[int], Optional[int]]:
    clauses: List[List[int]] = []
    cur: List[int] = []
    max_var = 0
    hdr_vars: Optional[int] = None
    hdr_clauses: Optional[int] = None

    with open(path, "r", encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("c"):
                continue
            if s.startswith("p"):
                parts = s.split()
                if len(parts) >= 4 and parts[1] == "cnf":
                    hdr_vars = int(parts[2])
                    hdr_clauses = int(parts[3])
                continue
            for tok in s.split():
                val = int(tok)
                if val == 0:
                    clauses.append([encode_lit(x) for x in cur])
                    cur = []
                else:
                    max_var = max(max_var, abs(val))
                    cur.append(val)
    if cur:
        raise ValueError(f"Unterminated clause at end of {path}: {cur}")
    return clauses, max_var, hdr_vars, hdr_clauses


# Action representation:
# ("del", ids: List[int])
# ("addRup", cid: int, lits: List[int], hints: List[int])
# ("addEmpty", cid: int, hints: List[int])
Action = Tuple


def parse_lrat(path: str) -> Tuple[List[Action], int, int]:
    actions: List[Action] = []
    max_cid = 0
    max_var = 0
    found_empty = False

    with open(path, "r", encoding="utf-8") as f:
        for lineno, line in enumerate(f, 1):
            s = line.strip()
            if not s or s.startswith("c"):
                continue
            toks = s.split()
            if len(toks) < 2:
                raise ValueError(f"Malformed LRAT line {lineno}: {s}")
            if toks[1] == "d":
                if toks[-1] != "0":
                    raise ValueError(f"LRAT deletion line {lineno} missing trailing 0: {s}")
                step_id = int(toks[0])
                ids = [int(x) for x in toks[2:-1]]
                for i in ids:
                    if i <= 0:
                        raise ValueError(f"Invalid deletion ID {i} on line {lineno}")
                max_cid = max([max_cid, step_id] + ids)
                actions.append(("del", ids))
                continue

            cid = int(toks[0])
            if cid <= 0:
                raise ValueError(f"Invalid clause ID {cid} on line {lineno}")
            max_cid = max(max_cid, cid)

            i = 1
            raw_lits: List[int] = []
            while i < len(toks) and toks[i] != "0":
                lit = int(toks[i])
                raw_lits.append(lit)
                max_var = max(max_var, abs(lit))
                i += 1
            if i >= len(toks) or toks[i] != "0":
                raise ValueError(f"LRAT line {lineno} missing 0 after clause literals: {s}")
            i += 1

            if toks[-1] != "0":
                raise ValueError(f"LRAT line {lineno} missing trailing 0: {s}")
            hints = [int(x) for x in toks[i:-1]]
            for h in hints:
                if h < 0:
                    raise ValueError(
                        f"RAT step detected (negative hint {h}) at clause ID {cid} line {lineno}; "
                        "LRATK2 only accepts pure RUP proofs"
                    )
                if h == 0:
                    raise ValueError(f"Unexpected 0 hint on line {lineno}: {s}")
                max_cid = max(max_cid, h)

            if not raw_lits:
                actions.append(("addEmpty", cid, hints))
                found_empty = True
                break
            else:
                lits = [encode_lit(x) for x in raw_lits]
                actions.append(("addRup", cid, lits, hints))

    if not found_empty:
        raise ValueError(f"LRAT file {path} never derived the empty clause")
    return actions, max_cid, max_var


def verify_rup_python(clauses: List[List[int]], actions: List[Action]) -> None:
    """Strict mirror of LRATK2.Checker RUP semantics (empty BitAssign per step)."""
    db: Dict[int, List[int]] = {i + 1: c for i, c in enumerate(clauses)}
    for step_idx, act in enumerate(actions):
        if act[0] == "del":
            for cid in act[1]:
                db.pop(cid, None)
            continue

        _, cid = act[0], act[1]
        if act[0] == "addRup":
            c = act[2]
            hints = act[3]
        else:
            c = []
            hints = act[2]

        assigned = set()
        taut = False
        for l in c:
            if l in assigned:
                taut = True
                break
            assigned.add(neg_lit(l))

        if not taut:
            conflict = False
            for h in hints:
                if h not in db:
                    raise ValueError(f"Step {step_idx} (cid {cid}): hint {h} not in DB")
                cl = db[h]
                unit: Optional[int] = None
                non_unit = False
                for l in cl:
                    if neg_lit(l) in assigned:
                        continue
                    if unit is None:
                        unit = l
                    elif unit != l:
                        non_unit = True
                        break
                if non_unit:
                    raise ValueError(f"Step {step_idx} (cid {cid}): hint {h} is non-unit")
                if unit is None:
                    conflict = True
                    break
                assigned.add(unit)
            if not conflict:
                raise ValueError(f"Step {step_idx} (cid {cid}): hints exhausted without conflict")

        if act[0] == "addRup":
            db[cid] = c


def trim_lrat_cone(
    clauses: List[List[int]],
    actions: List[Action],
    emit_dels: bool = False,
) -> Tuple[List[List[int]], List[Action], List[int], Dict[int, int], int]:
    """Exact backward-cone LRAT trimmer + compact ID renumbering.

    1. Resolves each hint reference forward in time (handles ID reuse safely).
    2. Runs backward BFS from `addEmpty` to retain only reachable `addRup` steps and core CNF clauses.
    3. Sorts retained CNF clauses in original order (`isSubseq` compatible) and renumbers:
         core CNF -> 1 .. |core|
         kept addRup -> |core|+1 .. |core|+|kept_addRup|
         addEmpty -> |core|+|kept_addRup|+1
    4. Tracks exact last-use step index (in `trimmed_actions`) for every compact ID.
    """
    active: Dict[int, Tuple[str, int]] = {i + 1: ("cnf", i) for i in range(len(clauses))}
    res_hints: Dict[int, List[Tuple[str, int]]] = {}
    empty_step: Optional[int] = None

    for idx, act in enumerate(actions):
        kind = act[0]
        if kind == "del":
            for cid in act[1]:
                active.pop(cid, None)
        elif kind == "addRup":
            _, cid, _, hints = act
            resolved = []
            for h in hints:
                if h not in active:
                    raise ValueError(f"Trim: hint {h} not active at step {idx} (cid {cid})")
                resolved.append(active[h])
            res_hints[idx] = resolved
            active[cid] = ("add", idx)
        elif kind == "addEmpty":
            _, cid, hints = act
            resolved = []
            for h in hints:
                if h not in active:
                    raise ValueError(f"Trim: hint {h} not active at addEmpty step {idx} (cid {cid})")
                resolved.append(active[h])
            res_hints[idx] = resolved
            empty_step = idx
            break

    if empty_step is None:
        raise ValueError("Trim: no addEmpty step found")

    visited: Set[Tuple[str, int]] = {("add", empty_step)}
    used_cnf: Set[int] = set()
    stack: List[Tuple[str, int]] = [("add", empty_step)]
    while stack:
        node = stack.pop()
        for hnode in res_hints[node[1]]:
            if hnode[0] == "cnf":
                used_cnf.add(hnode[1])
            elif hnode not in visited:
                visited.add(hnode)
                stack.append(hnode)

    core_indices = sorted(used_cnf)
    core_clauses = [clauses[i] for i in core_indices]
    kept_adds = sorted(s for (k, s) in visited if k == "add" and s != empty_step)

    node_to_cid: Dict[Tuple[str, int], int] = {}
    for new_id, orig_idx in enumerate(core_indices, 1):
        node_to_cid[("cnf", orig_idx)] = new_id
    next_cid = len(core_clauses) + 1
    for s in kept_adds:
        node_to_cid[("add", s)] = next_cid
        next_cid += 1
    node_to_cid[("add", empty_step)] = next_cid
    max_cid = next_cid

    # Compute last-use position (in trimmed addRup+addEmpty sequence, ignoring del steps)
    all_steps = kept_adds + [empty_step]
    last_use_node: Dict[Tuple[str, int], int] = {}
    for pos, s in enumerate(all_steps):
        for u in res_hints[s]:
            last_use_node[u] = pos

    trimmed_pre: List[Action] = []
    for s in kept_adds:
        cid_new = node_to_cid[("add", s)]
        lits = actions[s][2]
        hints_new = [node_to_cid[u] for u in res_hints[s]]
        trimmed_pre.append(("addRup", cid_new, lits, hints_new))
    empty_hints_new = [node_to_cid[u] for u in res_hints[empty_step]]
    trimmed_pre.append(("addEmpty", node_to_cid[("add", empty_step)], empty_hints_new))

    if not emit_dels:
        last_use_by_cid = {node_to_cid[u]: pos for u, pos in last_use_node.items()}
        return core_clauses, trimmed_pre, core_indices, last_use_by_cid, max_cid

    # Optional eager deletion mode (preserves exact last_use_by_cid in output action indices)
    dels_at: Dict[int, List[int]] = {}
    for u, pos in last_use_node.items():
        if pos < len(kept_adds):  # don't delete after addEmpty
            dels_at.setdefault(pos, []).append(node_to_cid[u])

    trimmed_with_dels: List[Action] = []
    pos_map: Dict[int, int] = {}
    for pos, act in enumerate(trimmed_pre):
        pos_map[pos] = len(trimmed_with_dels)
        trimmed_with_dels.append(act)
        if pos in dels_at:
            trimmed_with_dels.append(("del", sorted(dels_at[pos])))
    last_use_by_cid = {node_to_cid[u]: pos_map[pos] for u, pos in last_use_node.items()}
    return core_clauses, trimmed_with_dels, core_indices, last_use_by_cid, max_cid


def auto_fuel(max_cid: int) -> int:
    f = 0
    cap = 1
    while cap <= max_cid:
        f += 1
        cap *= 4
    return max(4, min(12, f))


def pack_tokens(tokens: List[int], base: int, pad_tok: int) -> List[int]:
    toks = list(tokens)
    rem = len(toks) % 16
    if rem != 0:
        toks.extend([pad_tok] * (16 - rem))
    if not toks:
        toks = [pad_tok] * 16
    words: List[int] = []
    for i in range(0, len(toks), 16):
        w = 0
        mult = 1
        for j in range(16):
            t = toks[i + j]
            if t < 0 or t >= base:
                raise ValueError(f"Token {t} out of range for base {base}")
            w += t * mult
            mult *= base
        words.append(w)
    return words


def encode_cnf_tokens(clauses: List[List[int]]) -> List[int]:
    toks: List[int] = []
    for c in clauses:
        toks.extend(c)
        toks.append(0)
    toks.append(1)
    return toks


def encode_adds_tokens(adds: List[Tuple[int, List[int]]]) -> List[int]:
    toks: List[int] = []
    for cid, c in adds:
        if cid <= 0:
            raise ValueError(f"Invalid add cid {cid} in encode_adds_tokens")
        toks.append(cid)
        toks.extend(c)
        toks.append(0)
    toks.append(0)
    return toks


def encode_proof_tokens(actions: List[Action]) -> List[int]:
    toks: List[int] = []
    for act in actions:
        if act[0] == "addRup":
            _, cid, lits, hints = act
            toks.append(1)
            toks.append(cid)
            toks.extend(lits)
            toks.append(0)
            toks.extend(hints)
            toks.append(0)
        elif act[0] == "del":
            _, ids = act
            toks.append(2)
            toks.extend(ids)
            toks.append(0)
        elif act[0] == "addEmpty":
            _, cid, hints = act
            toks.append(3)
            toks.append(cid)
            toks.extend(hints)
            toks.append(0)
    toks.append(0)
    return toks


def action_hints(act: Action) -> int:
    if act[0] == "addRup":
        return len(act[3])
    if act[0] == "addEmpty":
        return len(act[2])
    return 1


def action_cost(act: Action) -> int:
    if act[0] == "addRup":
        return max(1, len(act[3]))
    if act[0] == "addEmpty":
        return max(1, len(act[2]))
    return max(1, 2 * len(act[1]))


def _write_if_changed(path: str, content: str) -> None:
    if os.path.exists(path):
        with open(path, "r", encoding="utf-8") as f:
            if f.read() == content:
                return
    with open(path, "w", encoding="utf-8") as f:
        f.write(content)


def split_chunks(actions: List[Action], k: int, max_del_batch: int = 200) -> List[List[Action]]:
    if k <= 1:
        return [actions]
    expanded: List[Action] = []
    for a in actions:
        if a[0] == "del" and len(a[1]) > max_del_batch:
            ids = a[1]
            for i in range(0, len(ids), max_del_batch):
                expanded.append(("del", ids[i:i + max_del_batch]))
        else:
            expanded.append(a)
    if k > len(expanded):
        raise ValueError(f"Cannot split {len(expanded)} actions into {k} non-empty chunks")
    chunks: List[List[Action]] = []
    idx = 0
    for c_idx in range(k):
        rem_chunks = k - c_idx
        if rem_chunks == 1:
            chunks.append(expanded[idx:])
            break
        remaining_w = sum(action_cost(a) for a in expanded[idx:])
        target = remaining_w / rem_chunks
        cur: List[Action] = []
        cur_w = 0
        max_end = len(expanded) - (rem_chunks - 1)
        while idx < max_end:
            w = action_cost(expanded[idx])
            if cur and cur_w + w > target and abs((cur_w + w) - target) > abs(cur_w - target):
                break
            cur.append(expanded[idx])
            cur_w += w
            idx += 1
            if cur_w >= target:
                break
        if not cur:
            cur.append(expanded[idx])
            idx += 1
        chunks.append(cur)
    assert sum(len(ch) for ch in chunks) == len(expanded)
    assert chunks[-1][-1][0] == "addEmpty"
    return chunks


def fmt_nat_list(xs: List[int]) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def fmt_action(act: Action) -> str:
    if act[0] == "del":
        return f".del {fmt_nat_list(act[1])}"
    if act[0] == "addRup":
        _, cid, lits, hints = act
        return f".addRup {cid} {fmt_nat_list(lits)} {fmt_nat_list(hints)}"
    _, cid, hints = act
    return f".addEmpty {cid} {fmt_nat_list(hints)}"


def emit_word_defs(lines: List[str], prefix: str, words: List[int], word_chunk: int) -> str:
    if len(words) <= word_chunk:
        lines.append(f"private def {prefix}Words : List Nat := {fmt_nat_list(words)}")
        return f"{prefix}Words"
    names = []
    for idx, i in enumerate(range(0, len(words), word_chunk)):
        nm = f"{prefix}W{idx}"
        lines.append(f"private def {nm} : List Nat := {fmt_nat_list(words[i:i + word_chunk])}")
        names.append(nm)
    lines.append(f"private def {prefix}Words : List Nat := " + " ++ ".join(names))
    return f"{prefix}Words"


def emit_plain_cnf(lines: List[str], def_name: str, clauses: List[List[int]], word_chunk: int) -> None:
    if len(clauses) <= word_chunk:
        body = ", ".join(fmt_nat_list(c) for c in clauses)
        lines.append(f"def {def_name} : CNF := [{body}]")
        return
    names = []
    for idx, i in enumerate(range(0, len(clauses), word_chunk)):
        nm = f"{def_name}C{idx}"
        body = ", ".join(fmt_nat_list(c) for c in clauses[i:i + word_chunk])
        lines.append(f"private def {nm} : CNF := [{body}]")
        names.append(nm)
    lines.append(f"def {def_name} : CNF := " + " ++ ".join(names))


def emit_plain_proof(lines: List[str], def_name: str, actions: List[Action], word_chunk: int, vis: str = "def") -> None:
    if len(actions) <= word_chunk:
        body = ", ".join(fmt_action(a) for a in actions)
        lines.append(f"{vis} {def_name} : Proof := [{body}]")
        return
    names = []
    for idx, i in enumerate(range(0, len(actions), word_chunk)):
        nm = f"{def_name}Part{idx}"
        body = ", ".join(fmt_action(a) for a in actions[i:i + word_chunk])
        lines.append(f"private def {nm} : Proof := [{body}]")
        names.append(nm)
    lines.append(f"{vis} {def_name} : Proof := " + " ++ ".join(names))


def _split4_idx(xs):
    s1, s2, s3, s0 = [], [], [], []
    for i, x in enumerate(xs):
        m = i % 4
        if m == 0: s1.append(x)
        elif m == 1: s2.append(x)
        elif m == 2: s3.append(x)
        else: s0.append(x)
    return s1, s2, s3, s0


def _build_trie_py(fuel: int, xs):
    if not xs:
        return None
    h, rest = xs[0], xs[1:]
    if fuel == 0 or not rest:
        return (h, None, None, None, None)
    s1, s2, s3, s0 = _split4_idx(rest)
    s0p = [] if not s0 else [None] + s0
    return (
        h,
        _build_trie_py(fuel - 1, s0p),
        _build_trie_py(fuel - 1, s1),
        _build_trie_py(fuel - 1, s2),
        _build_trie_py(fuel - 1, s3),
    )


def _trie_set_py(fuel: int, node, k: int, val):
    if fuel == 0:
        if k == 0:
            if node is None:
                return (val, None, None, None, None)
            return (val, node[1], node[2], node[3], node[4])
        return node
    if node is None:
        if k == 0:
            return (val, None, None, None, None)
        q, r = divmod(k, 4)
        kids = [None, None, None, None]
        kids[r] = _trie_set_py(fuel - 1, None, q, val)
        return (None, kids[0], kids[1], kids[2], kids[3])
    v, c0, c1, c2, c3 = node
    if k == 0:
        return (val, c0, c1, c2, c3)
    q, r = divmod(k, 4)
    kids = [c0, c1, c2, c3]
    kids[r] = _trie_set_py(fuel - 1, kids[r], q, val)
    return (v, kids[0], kids[1], kids[2], kids[3])


def _fmt_trie(node) -> str:
    if node is None:
        return ".empty"
    v, c0, c1, c2, c3 = node
    vs = "none" if v is None else f"(some {fmt_nat_list(v)})"
    return f"(.node {vs} {_fmt_trie(c0)} {_fmt_trie(c1)} {_fmt_trie(c2)} {_fmt_trie(c3)})"


def _emit_trie_file(path: str, mod_ns: str, def_name: str, root_node, sub_depth: int = 3) -> None:
    """Emit a static `ClauseDB` file with shallow private subtree defs (`O(1)` Lean parser depth)."""
    lines = ["import LRATK2.Sound", "", "set_option Elab.async false", "", f"namespace {mod_ns}", "open LRATK2", ""]

    def emit_sub(node, nm: str, depth: int, pub: bool) -> str:
        vis = "def" if pub else "private def"
        if node is None:
            lines.append(f"{vis} {nm} : ClauseDB := .empty")
            return nm
        if depth <= 0:
            lines.append(f"{vis} {nm} : ClauseDB := {_fmt_trie(node)}")
            return nm
        v, a0, a1, a2, a3 = node
        vs = "none" if v is None else f"(some {fmt_nat_list(v)})"
        kids = [emit_sub(ch, f"{nm}_{i}", depth - 1, False) for i, ch in enumerate((a0, a1, a2, a3))]
        lines.append(f"{vis} {nm} : ClauseDB := .node {vs} " + " ".join(kids))
        return nm

    emit_sub(root_node, def_name, sub_depth, True)
    lines.append("")
    lines.append(f"end {mod_ns}")
    _write_if_changed(path, "\n".join(lines) + "\n")


def _emit_shard_file(path: str, mod_ns: str, shard_node, q_leaves_depth: int = 2) -> None:
    """Emit one depth-1 shard (`shard := .node v q0 q1 q2 q3`) with public `q0..q3`."""
    lines = ["import LRATK2.Sound", "", "set_option Elab.async false", "", f"namespace {mod_ns}", "open LRATK2", ""]

    def emit_sub(node, nm: str, depth: int, pub: bool) -> str:
        vis = "def" if pub else "private def"
        if node is None:
            lines.append(f"{vis} {nm} : ClauseDB := .empty")
            return nm
        if depth <= 0:
            lines.append(f"{vis} {nm} : ClauseDB := {_fmt_trie(node)}")
            return nm
        v, a0, a1, a2, a3 = node
        vs = "none" if v is None else f"(some {fmt_nat_list(v)})"
        kids = [emit_sub(ch, f"{nm}_{i}", depth - 1, False) for i, ch in enumerate((a0, a1, a2, a3))]
        lines.append(f"{vis} {nm} : ClauseDB := .node {vs} " + " ".join(kids))
        return nm

    if shard_node is None:
        for r2 in range(4):
            lines.append(f"def q{r2} : ClauseDB := .empty")
        lines.append("def shard : ClauseDB := .empty")
    else:
        v, a0, a1, a2, a3 = shard_node
        vs = "none" if v is None else f"(some {fmt_nat_list(v)})"
        for r2, ch in enumerate((a0, a1, a2, a3)):
            emit_sub(ch, f"q{r2}", q_leaves_depth, True)
        lines.append(f"def shard : ClauseDB := .node {vs} q0 q1 q2 q3")
    lines.append("")
    lines.append(f"end {mod_ns}")
    _write_if_changed(path, "\n".join(lines) + "\n")


def _compute_base(max_var: int, max_cid: int) -> int:
    max_tok = max(3, 2 * max_var + 1, max_cid)
    if max_tok < 65536:
        return 65536
    if max_tok < 1048576:
        return 1048576
    if max_tok < 16777216:
        return 16777216
    raise ValueError(f"max_tok={max_tok} exceeds 24-bit limit (16,777,216)")


def emit_sharded_instance(
    args,
    clauses: List[List[int]],
    core_clauses: List[List[int]],
    core_indices: List[int],
    actions: List[Action],
    last_use_by_cid: Dict[int, int],
    fuel: int,
    base: int,
    cnf_sha: str,
    lrat_sha: str,
    hdr_vars,
    hdr_clauses,
    max_var: int,
    orig_max_cid: int,
    compact_max_cid: int,
    orig_n_add: int,
    orig_n_del: int,
    orig_n_hints: int,
) -> int:
    if fuel < 2:
        raise ValueError("--sharded requires fuel >= 2")
    if not args.out.endswith(".lean"):
        raise ValueError("--out must end with .lean")

    sub_dir = args.out[:-5]
    os.makedirs(sub_dir, exist_ok=True)
    mod_base = args.out[:-5].replace(os.sep, ".").lstrip(".")
    ns_base = args.name

    # 1. Partition full CNF into packed shards of ~cnf_part_size clauses (O1)
    n_cnf = len(clauses)
    req_sz = getattr(args, "cnf_part_size", 4096)
    cnf_part_sz = max(1, req_sz)
    cnf_parts: List[List[int]] = []
    for i in range(0, n_cnf, cnf_part_sz):
        cnf_parts.append(clauses[i:i + cnf_part_sz])
    if not cnf_parts:
        cnf_parts = [[]]
    num_cnf_parts = len(cnf_parts)

    # Partition core_indices into the exact CNF shards they came from (ascending order preserved!)
    core_parts: List[List[List[int]]] = [[] for _ in range(num_cnf_parts)]
    for orig_idx in core_indices:
        k = orig_idx // cnf_part_sz
        core_parts[k].append(clauses[orig_idx])

    # Split actions into K chunks and epochs first so we know max_live_clauses
    chunks = split_chunks(actions, args.chunks)
    snap_max = args.snap_max_adds
    epochs: List[Tuple[int, int]] = []
    cur_start = 0
    cur_adds = 0
    for j, ch in enumerate(chunks):
        ch_adds = sum(1 for a in ch if a[0] == "addRup")
        if j > cur_start and snap_max > 0 and cur_adds + ch_adds > snap_max:
            epochs.append((cur_start, j))
            cur_start = j
            cur_adds = ch_adds
        else:
            cur_adds += ch_adds
    epochs.append((cur_start, len(chunks)))

    # Simulate live clauses at every epoch boundary to decide whether DB0/Snaps need 4-way sharding
    chunk_action_end: List[int] = []
    act_cursor = 0
    for ch in chunks:
        act_cursor += len(ch)
        chunk_action_end.append(act_cursor)

    live_map: Dict[int, List[int]] = {cid: cl for cid, cl in enumerate(core_clauses, 1)}
    snap_live_maps: List[Dict[int, List[int]]] = []
    max_live = len(live_map)
    for e_idx, (ep_start, ep_end) in enumerate(epochs[:-1]):
        for j in range(ep_start, ep_end):
            for a in chunks[j]:
                if a[0] == "addRup":
                    live_map[a[1]] = a[2]
        cutoff = chunk_action_end[ep_end - 1]
        live_map = {cid: cl for cid, cl in live_map.items() if last_use_by_cid.get(cid, -1) >= cutoff}
        snap_live_maps.append(dict(live_map))
        max_live = max(max_live, len(live_map))

    use_4way_db = (len(core_clauses) > args.shard_db_threshold) or (max_live > args.shard_db_threshold)

    # Precompute depth-2 core slices if use_4way_db is enabled
    core_indexed = list(enumerate(core_clauses))
    if use_4way_db:
        opt_core_idx = [None] + core_indexed
        s1_idx, s2_idx, s3_idx, s0_idx = _split4_idx(opt_core_idx[1:])
        d1_tails = [s0_idx, s1_idx[1:], s2_idx[1:], s3_idx[1:]]
        d1_roots = [
            None,
            s1_idx[0] if s1_idx else None,
            s2_idx[0] if s2_idx else None,
            s3_idx[0] if s3_idx else None,
        ]
        # Map core global index -> CNF part k
        core_global_to_part = [orig_idx // cnf_part_sz for orig_idx in core_indices]
        q_has_pfx = [[False] * 4 for _ in range(4)]
        q_slices = [[[[] for _ in range(num_cnf_parts)] for _ in range(4)] for _ in range(4)]
        for r1 in range(4):
            tail = d1_tails[r1]
            if tail:
                ss1, ss2, ss3, ss0 = _split4_idx(tail)
                q_has_pfx[r1][0] = len(ss0) > 0
                d2_lists = [ss0, ss1, ss2, ss3]
            else:
                d2_lists = [[], [], [], []]
            for r2 in range(4):
                for idx, cl in d2_lists[r2]:
                    q_slices[r1][r2][core_global_to_part[idx]].append(cl)

    # Emit CNF_0 .. CNF_{num_cnf_parts - 1}
    build_order: List[str] = []
    for k, part_cls in enumerate(cnf_parts):
        p_path = os.path.join(sub_dir, f"CNF_{k}.lean")
        p_ns = f"{ns_base}.CNF_{k}"
        part_core = core_parts[k]
        lines = ["import LRATK2.Sound", "", "set_option Elab.async false", "", f"namespace {p_ns}", "open LRATK2", ""]

        cnf_words = pack_tokens(encode_cnf_tokens(part_cls), base, pad_tok=1)
        wname = emit_word_defs(lines, "cnf", cnf_words, args.word_chunk)
        lines.append(f"def cnf : CNF := decodeCNF {base} {wname}")

        if part_core:
            core_words = pack_tokens(encode_cnf_tokens(part_core), base, pad_tok=1)
            cwname = emit_word_defs(lines, "core", core_words, args.word_chunk)
            lines.append(f"def core : CNF := decodeCNF {base} {cwname}")
        else:
            lines.append("def core : CNF := []")

        chk_hd = "true" if (k == 0 and part_cls) else "false"
        hd_expr = fmt_nat_list(part_cls[0]) if (k == 0 and part_cls) else "[]"
        chk_tl = "true" if (k == num_cnf_parts - 1 and part_cls) else "false"
        tl_expr = fmt_nat_list(part_cls[-1]) if (k == num_cnf_parts - 1 and part_cls) else "[]"

        lines.append("set_option maxHeartbeats 0 in set_option maxRecDepth 200000 in")
        lines.append(
            f"private theorem cnf_ok : checkCNFShard cnf core {len(part_cls)} "
            f"{chk_hd} {hd_expr} {chk_tl} {tl_expr} = true := by decide +kernel"
        )
        lines.append(f"theorem cnf_len : cnf.length = {len(part_cls)} := checkCNFShard_len cnf_ok")
        if k == 0 and part_cls:
            lines.append(f"theorem cnf_head : cnf.head? = some {fmt_nat_list(part_cls[0])} := checkCNFShard_head cnf_ok")
        if k == num_cnf_parts - 1 and part_cls:
            lines.append(f"theorem cnf_last : cnf.getLast? = some {fmt_nat_list(part_cls[-1])} := checkCNFShard_last cnf_ok")
        lines.append("theorem core_sub : isSubseq cnf core = true := checkCNFShard_sub cnf_ok")

        if use_4way_db:
            for r1 in range(1, 4):
                if d1_roots[r1] is not None and core_global_to_part[d1_roots[r1][0]] == k:
                    cl = d1_roots[r1][1]
                    lines.append(f"def rootVal_{r1} : CNF := [{fmt_nat_list(cl)}]")
                    lines.append("set_option maxHeartbeats 0 in set_option maxRecDepth 200000 in")
                    lines.append(f"theorem rootVal_{r1}_sub : isSubseq core rootVal_{r1} = true := by decide +kernel")
            for r1 in range(4):
                for r2 in range(4):
                    sl = q_slices[r1][r2][k]
                    lines.append(f"def sl_{r1}_{r2} : CNF := [" + ", ".join(fmt_nat_list(c) for c in sl) + "]")
                    lines.append("set_option maxHeartbeats 0 in set_option maxRecDepth 200000 in")
                    lines.append(f"theorem sub_{r1}_{r2} : isSubseq core sl_{r1}_{r2} = true := by decide +kernel")

        lines.append("")
        lines.append(f"end {p_ns}")
        _write_if_changed(p_path, "\n".join(lines) + "\n")
        build_order.append(p_path)

    # Emit CNF.lean
    cnf_path = os.path.join(sub_dir, "CNF.lean")
    cnf_lines = ["import LRATK2.Sound"]
    for k in range(num_cnf_parts):
        cnf_lines.append(f"import {mod_base}.CNF_{k}")
    cnf_lines.extend(["", "set_option Elab.async false", "", f"namespace {ns_base}.CNF", "open LRATK2", ""])
    cnf_lines.append("def cnf : LRATK2.CNF := " + " ++ ".join(f"{ns_base}.CNF_{k}.cnf" for k in range(num_cnf_parts)))
    cnf_lines.append("def core : LRATK2.CNF := " + " ++ ".join(f"{ns_base}.CNF_{k}.core" for k in range(num_cnf_parts)))
    cnf_lines.append("")
    cnf_lines.append("theorem cnf_len : cnf.length = " + str(n_cnf) + " := by")
    len_thms = ", ".join(f"{ns_base}.CNF_{k}.cnf_len" for k in range(num_cnf_parts))
    cnf_lines.append(f"  simp only [cnf, List.length_append, {len_thms}]")
    if clauses:
        cnf_lines.append(f"theorem cnf_head : cnf.head? = some {fmt_nat_list(clauses[0])} := by")
        if num_cnf_parts == 1:
            cnf_lines.append(f"  exact {ns_base}.CNF_0.cnf_head")
        else:
            cnf_lines.append(f"  have hh := {ns_base}.CNF_0.cnf_head")
            cnf_lines.append(f"  cases h0 : {ns_base}.CNF_0.cnf with")
            cnf_lines.append("  | nil => rw [h0] at hh; cases hh")
            cnf_lines.append("  | cons x xs => simp only [cnf, List.append_assoc, h0, List.cons_append, List.head?_cons] at hh ⊢; exact hh")
        cnf_lines.append("private theorem getLast?_app_cons {α : Type _} (a : List α) (x : α) (xs : List α) :")
        cnf_lines.append("    (a ++ x :: xs).getLast? = (x :: xs).getLast? := by")
        cnf_lines.append("  induction a with")
        cnf_lines.append("  | nil => rfl")
        cnf_lines.append("  | cons _ a ih => cases a with | nil => rfl | cons _ _ => exact ih")
        cnf_lines.append(f"theorem cnf_last : cnf.getLast? = some {fmt_nat_list(clauses[-1])} := by")
        if num_cnf_parts == 1:
            cnf_lines.append(f"  exact {ns_base}.CNF_0.cnf_last")
        else:
            cnf_lines.append(f"  have hl := {ns_base}.CNF_{num_cnf_parts-1}.cnf_last")
            cnf_lines.append(f"  cases hlast : {ns_base}.CNF_{num_cnf_parts-1}.cnf with")
            cnf_lines.append("  | nil => rw [hlast] at hl; cases hl")
            cnf_lines.append("  | cons x xs => rw [cnf, hlast, getLast?_app_cons, ← hlast]; exact hl")

    for k in range(num_cnf_parts):
        cnf_lines.append(f"theorem entails_part_{k} {{c : Clause}} (hc : c ∈ {ns_base}.CNF_{k}.cnf) : Entails cnf c := by")
        cnf_lines.append("  apply entails_of_mem")
        if num_cnf_parts == 1:
            cnf_lines.append("  exact hc")
        else:
            cnf_lines.append("  unfold cnf")
            unfold_str = ("List.mem_append_left _ (" * (num_cnf_parts - 1 - k))
            if k < num_cnf_parts - 1:
                rhs = "hc" if k == 0 else "List.mem_append_right _ hc"
                cnf_lines.append("  exact " + unfold_str + rhs + (")" * (num_cnf_parts - 1 - k)))
            else:
                cnf_lines.append("  exact List.mem_append_right _ hc")

        cnf_lines.append(f"theorem entails_core_part_{k} {{c : Clause}} (hc : c ∈ {ns_base}.CNF_{k}.core) : Entails cnf c :=")
        cnf_lines.append(f"  entails_part_{k} (mem_of_isSubseq {ns_base}.CNF_{k}.core_sub c hc)")

    cnf_lines.append("theorem core_entails : ∀ c ∈ core, Entails cnf c := by")
    cnf_lines.append("  intro c hc")
    if num_cnf_parts == 1:
        cnf_lines.append(f"  exact entails_core_part_0 hc")
    else:
        cnf_lines.append("  unfold core at hc")
        for k in range(num_cnf_parts - 1, 0, -1):
            cnf_lines.append("  rcases List.mem_append.mp hc with hc | hcur")
            cnf_lines.append(f"  case inr => exact entails_core_part_{k} hcur")
        cnf_lines.append("  exact entails_core_part_0 hc")

    cnf_lines.append("")
    cnf_lines.append(f"end {ns_base}.CNF")
    _write_if_changed(cnf_path, "\n".join(cnf_lines) + "\n")
    build_order.append(cnf_path)

    # 2. Emit Core-Only DB0 (+ DB0_Proof)
    root0 = _build_trie_py(fuel, [None] + core_clauses)
    if not use_4way_db:
        db0_path = os.path.join(sub_dir, "DB0.lean")
        _emit_trie_file(db0_path, f"{ns_base}.DB0", "db0", root0, sub_depth=3)
        build_order.append(db0_path)

        db0p_path = os.path.join(sub_dir, "DB0_Proof.lean")
        _write_if_changed(db0p_path, "\n".join([
            f"import {mod_base}.CNF",
            f"import {mod_base}.DB0",
            "", "set_option Elab.async false", "", f"namespace {ns_base}.DB0_Proof", "open LRATK2", "",
            "set_option maxHeartbeats 0 in set_option maxRecDepth 200000 in",
            f"private theorem db0_eq : ClauseDB.beq {fuel + 1} {ns_base}.DB0.db0 (ClauseDB.ofCNF {fuel} {ns_base}.CNF.core) = true := by decide +kernel",
            f"theorem db_sound : DBSound {fuel} {ns_base}.CNF.cnf {ns_base}.DB0.db0 :=",
            f"  dbSound_of_beq {fuel + 1} {fuel} db0_eq (dbSound_of_core_entails {fuel} {ns_base}.CNF.cnf {ns_base}.CNF.core {ns_base}.CNF.core_entails)",
            "", f"end {ns_base}.DB0_Proof", "",
        ]))
        build_order.append(db0p_path)
    else:
        for r1 in range(4):
            s_path = os.path.join(sub_dir, f"DB0_S{r1}.lean")
            _emit_shard_file(s_path, f"{ns_base}.DB0_S{r1}", root0[1 + r1] if root0 else None)
            build_order.append(s_path)
        db0_path = os.path.join(sub_dir, "DB0.lean")
        _write_if_changed(db0_path, "\n".join([
            "import LRATK2.Sound",
            *(f"import {mod_base}.DB0_S{r1}" for r1 in range(4)),
            "", "set_option Elab.async false", "", f"namespace {ns_base}.DB0", "open LRATK2", "",
            "def db0 : ClauseDB := .node none " + " ".join(f"{ns_base}.DB0_S{r1}.shard" for r1 in range(4)),
            "", f"end {ns_base}.DB0", "",
        ]))
        build_order.append(db0_path)

        for r1 in range(4):
            pr_path = os.path.join(sub_dir, f"DB0_Proof_{r1}.lean")
            pr_ns = f"{ns_base}.DB0_Proof_{r1}"
            lines = [
                f"import {mod_base}.CNF",
                f"import {mod_base}.DB0_S{r1}",
                "", "set_option Elab.async false", "", f"namespace {pr_ns}", "open LRATK2", "",
            ]
            if r1 == 0 or d1_roots[r1] is None:
                lines.append("theorem root_entails : ∀ c, (none : Option Clause) = some c → Entails " + f"{ns_base}.CNF.cnf c := fun _ h => by cases h")
            else:
                ridx, cl = d1_roots[r1]
                rpart = core_global_to_part[ridx]
                lines.append(f"theorem root_entails : ∀ c, some {fmt_nat_list(cl)} = some c → Entails {ns_base}.CNF.cnf c := by")
                lines.append("  intro c hc; cases hc")
                lines.append(f"  exact {ns_base}.CNF.entails_core_part_{rpart} (mem_of_isSubseq {ns_base}.CNF_{rpart}.rootVal_{r1}_sub {fmt_nat_list(cl)} (by decide))")
            for r2 in range(4):
                ls_expr = "[" + ", ".join(f"{ns_base}.CNF_{k}.sl_{r1}_{r2}" for k in range(num_cnf_parts)) + "]"
                pfx_expr = "[(none : Option Clause)]" if q_has_pfx[r1][r2] else "([] : List (Option Clause))"
                lines.append(f"private def ls_{r2} : List LRATK2.CNF := {ls_expr}")
                lines.append("set_option maxHeartbeats 0 in set_option maxRecDepth 200000 in")
                lines.append(
                    f"private theorem q{r2}_eq : ClauseDB.beq {fuel} {ns_base}.DB0_S{r1}.q{r2} "
                    f"(Trie4.ofOptList {fuel - 2} ({pfx_expr} ++ ls_{r2}.flatten.map some)) = true := by decide +kernel"
                )
                lines.append(f"theorem q{r2}_sound : DBSound {fuel - 2} {ns_base}.CNF.cnf {ns_base}.DB0_S{r1}.q{r2} := by")
                lines.append(f"  refine dbSound_of_optConcat (fb := {fuel - 2}) (pfx := {pfx_expr}) (ls := ls_{r2}) ?_ ?_ q{r2}_eq")
                if q_has_pfx[r1][r2]:
                    lines.append("  · intro c hc; rcases List.mem_singleton.mp hc with hnone; cases hnone")
                else:
                    lines.append("  · intro c hc; cases hc")
                lines.append("  · intro g hg c hcg")
                lines.append("    unfold ls_" + str(r2) + " at hg")
                for k in range(num_cnf_parts):
                    if k < num_cnf_parts - 1:
                        lines.append("    rcases List.mem_cons.mp hg with rfl | hg")
                        lines.append(f"    · exact {ns_base}.CNF.entails_core_part_{k} (mem_of_isSubseq {ns_base}.CNF_{k}.sub_{r1}_{r2} c hcg)")
                    else:
                        lines.append("    rcases List.mem_singleton.mp hg with rfl")
                        lines.append(f"    exact {ns_base}.CNF.entails_core_part_{k} (mem_of_isSubseq {ns_base}.CNF_{k}.sub_{r1}_{r2} c hcg)")
            lines.append(f"theorem shard_sound : DBSound {fuel - 1} {ns_base}.CNF.cnf {ns_base}.DB0_S{r1}.shard :=")
            lines.append("  dbSound_node root_entails q0_sound q1_sound q2_sound q3_sound")
            lines.append("")
            lines.append(f"end {pr_ns}")
            _write_if_changed(pr_path, "\n".join(lines) + "\n")
            build_order.append(pr_path)

        db0p_path = os.path.join(sub_dir, "DB0_Proof.lean")
        _write_if_changed(db0p_path, "\n".join([
            f"import {mod_base}.CNF",
            f"import {mod_base}.DB0",
            *(f"import {mod_base}.DB0_Proof_{r1}" for r1 in range(4)),
            "", "set_option Elab.async false", "", f"namespace {ns_base}.DB0_Proof", "open LRATK2", "",
            f"theorem db_sound : DBSound {fuel} {ns_base}.CNF.cnf {ns_base}.DB0.db0 :=",
            "  dbSound_node (fun _ h => by cases h) " + " ".join(f"{ns_base}.DB0_Proof_{r1}.shard_sound" for r1 in range(4)),
            "", f"end {ns_base}.DB0_Proof", "",
        ]))
        build_order.append(db0p_path)

    # 3. Emit ChunkGrps (O2 separated adds_j) and Live-Clause-Only Snapshots (O3 isSubset)
    cur_snap_tag = "DB0"
    cur_snap_db_expr = f"{ns_base}.DB0.db0"
    cur_snap_sound_expr = f"{ns_base}.DB0_Proof.db_sound"

    cpf = max(1, getattr(args, "chunks_per_file", 1))
    chunk_mod: dict = {}
    chunk_a: dict = {}
    chunk_sound: dict = {}

    for e_idx, (ep_start, ep_end) in enumerate(epochs):
        for g_start in range(ep_start, ep_end, cpf):
            g_end = min(ep_end, g_start + cpf)
            g_name = f"Chunk_{g_start}" if cpf == 1 else f"ChunkGrp_{g_start}_{g_end - 1}"
            ch_path = os.path.join(sub_dir, f"{g_name}.lean")
            ch_mod = f"{mod_base}.{g_name}"
            ch_ns = f"{ns_base}.{g_name}"
            prev_mods: List[str] = []
            for k in range(ep_start, g_start):
                if chunk_mod[k] not in prev_mods:
                    prev_mods.append(chunk_mod[k])
            lines = [
                f"import {mod_base}.CNF",
                f"import {mod_base}.{cur_snap_tag}",
                f"import {mod_base}.{cur_snap_tag}_Proof",
                *(f"import {m}" for m in prev_mods),
                "", "set_option Elab.async false", "", f"namespace {ch_ns}", "open LRATK2", "",
            ]
            for j in range(g_start, g_end):
                ch = chunks[j]
                suf = "" if cpf == 1 else f"_{j}"
                p_nm = f"p{suf}"
                a_nm = f"a{suf}"
                chunk_mod[j] = ch_mod
                chunk_a[j] = f"{ch_ns}.{a_nm}"
                chunk_sound[j] = f"{ch_ns}.{a_nm}_sound"

                ch_toks = encode_proof_tokens(ch)
                ch_words = pack_tokens(ch_toks, base, pad_tok=0)
                pname = emit_word_defs(lines, p_nm, ch_words, args.word_chunk)
                lines.append(f"def {p_nm} : Proof := decodeProof {base} {len(ch)} {pname}")

                is_final = (j == len(chunks) - 1)
                if not is_final:
                    ch_adds = [(a[1], a[2]) for a in ch if a[0] == "addRup"]
                    if ch_adds:
                        a_toks = encode_adds_tokens(ch_adds)
                        a_words = pack_tokens(a_toks, base, pad_tok=0)
                        aname = emit_word_defs(lines, a_nm, a_words, args.word_chunk)
                        lines.append(f"def {a_nm} : List (Nat × Clause) := decodeAdds {base} {aname}")
                    else:
                        lines.append(f"def {a_nm} : List (Nat × Clause) := []")

                db_nm = f"dbIn{suf}"
                if j == ep_start:
                    lines.append(f"private def {db_nm} : ClauseDB := {cur_snap_db_expr}")
                else:
                    prev_expr = " ++ ".join(chunk_a[k] for k in range(ep_start, j))
                    lines.append(f"private def {db_nm} : ClauseDB := ClauseDB.insertList {fuel} {cur_snap_db_expr} ({prev_expr})")

                lines.append("set_option maxHeartbeats 0 in set_option maxRecDepth 200000 in")
                chk_nm = f"chk{suf}" if not is_final else "chkFinal"
                if not is_final:
                    lines.append(f"theorem {chk_nm} : checkChunkAdds {fuel} {db_nm} {p_nm} {a_nm} = true := by decide +kernel")
                else:
                    lines.append(f"theorem {chk_nm} : checkFinal {fuel} {db_nm} {p_nm} = true := by decide +kernel")

                hdb_nm = f"hdbIn{suf}"
                lines.append(f"private theorem {hdb_nm} : DBSound {fuel} {ns_base}.CNF.cnf {db_nm} := by")
                if j == ep_start:
                    lines.append(f"  exact {cur_snap_sound_expr}")
                else:
                    first_k = ep_start
                    prev_h = chunk_sound[first_k]
                    prev_e = chunk_a[first_k]
                    for k in range(first_k + 1, j):
                        nh = f"hadds_{j}_{k}"
                        lines.append(f"  have {nh} : ∀ q ∈ {prev_e} ++ {chunk_a[k]}, Entails {ns_base}.CNF.cnf q.2 := by")
                        lines.append("    intro q hq")
                        lines.append("    rcases List.mem_append.mp hq with hql | hqr")
                        lines.append(f"    · exact {prev_h} q hql")
                        lines.append(f"    · exact {chunk_sound[k]} q hqr")
                        prev_h = nh
                        prev_e = f"{prev_e} ++ {chunk_a[k]}"
                    lines.append(f"  exact dbSound_insertList {cur_snap_sound_expr} {prev_h}")

                if not is_final:
                    lines.append(f"theorem {a_nm}_sound : ∀ q ∈ {a_nm}, Entails {ns_base}.CNF.cnf q.2 :=")
                    lines.append(f"  checkChunkAdds_sound {fuel} {ns_base}.CNF.cnf {db_nm} {p_nm} {a_nm} {hdb_nm} {chk_nm}")
                else:
                    lines.append(f"theorem unsat : {ns_base}.CNF.cnf.Unsat :=")
                    lines.append(f"  checkFinal_sound {fuel} {ns_base}.CNF.cnf {db_nm} {p_nm} {hdb_nm} {chk_nm}")
                lines.append("")

            lines.append(f"end {ch_ns}")
            _write_if_changed(ch_path, "\n".join(lines) + "\n")
            build_order.append(ch_path)

        # Build live-clause-only snapshot via ClauseDB.isSubset
        if e_idx < len(epochs) - 1:
            next_tag = f"Snap_{ep_end}"
            lmap = snap_live_maps[e_idx]
            snap_root = None
            for cid in sorted(lmap.keys()):
                snap_root = _trie_set_py(fuel, snap_root, cid, lmap[cid])

            ep_chunk_mods: List[str] = []
            for k in range(ep_start, ep_end):
                if chunk_mod[k] not in ep_chunk_mods:
                    ep_chunk_mods.append(chunk_mod[k])

            if not use_4way_db:
                snap_path = os.path.join(sub_dir, f"{next_tag}.lean")
                _emit_trie_file(snap_path, f"{ns_base}.{next_tag}", "db", snap_root, sub_depth=3)
                build_order.append(snap_path)

                sp_path = os.path.join(sub_dir, f"{next_tag}_Proof.lean")
                lines = [
                    f"import {mod_base}.CNF",
                    f"import {mod_base}.{cur_snap_tag}",
                    f"import {mod_base}.{cur_snap_tag}_Proof",
                    f"import {mod_base}.{next_tag}",
                    *(f"import {m}" for m in ep_chunk_mods),
                    "", "set_option Elab.async false", "", f"namespace {ns_base}.{next_tag}_Proof", "open LRATK2", "",
                ]
                prev_adds = " ++ ".join(chunk_a[k] for k in range(ep_start, ep_end))
                lines.append(f"private def epAdds : List (Nat × Clause) := {prev_adds}")
                lines.append(f"private theorem epAdds_sound : ∀ q ∈ epAdds, Entails {ns_base}.CNF.cnf q.2 := by")
                first_k = ep_start
                prev_h = chunk_sound[first_k]
                prev_e = chunk_a[first_k]
                for k in range(first_k + 1, ep_end):
                    nh = f"hadds_{k}"
                    lines.append(f"  have {nh} : ∀ q ∈ {prev_e} ++ {chunk_a[k]}, Entails {ns_base}.CNF.cnf q.2 := by")
                    lines.append("    intro q hq")
                    lines.append("    rcases List.mem_append.mp hq with hql | hqr")
                    lines.append(f"    · exact {prev_h} q hql")
                    lines.append(f"    · exact {chunk_sound[k]} q hqr")
                    prev_h = nh
                    prev_e = f"{prev_e} ++ {chunk_a[k]}"
                lines.append(f"  exact {prev_h}")
                lines.append("set_option maxHeartbeats 0 in set_option maxRecDepth 200000 in")
                lines.append(
                    f"private theorem snap_sub : ClauseDB.isSubset {fuel} {ns_base}.{next_tag}.db "
                    f"(ClauseDB.insertList {fuel} {cur_snap_db_expr} epAdds) = true := by decide +kernel"
                )
                lines.append(f"theorem db_sound : DBSound {fuel} {ns_base}.CNF.cnf {ns_base}.{next_tag}.db :=")
                lines.append(f"  dbSound_of_isSubset {fuel} snap_sub (dbSound_insertList {cur_snap_sound_expr} epAdds_sound)")
                lines.append("")
                lines.append(f"end {ns_base}.{next_tag}_Proof")
                _write_if_changed(sp_path, "\n".join(lines) + "\n")
                build_order.append(sp_path)
            else:
                for r1 in range(4):
                    s_path = os.path.join(sub_dir, f"{next_tag}_S{r1}.lean")
                    _emit_trie_file(s_path, f"{ns_base}.{next_tag}_S{r1}", "shard", snap_root[1 + r1] if snap_root else None, sub_depth=2)
                    build_order.append(s_path)
                snap_path = os.path.join(sub_dir, f"{next_tag}.lean")
                _write_if_changed(snap_path, "\n".join([
                    "import LRATK2.Sound",
                    *(f"import {mod_base}.{next_tag}_S{r1}" for r1 in range(4)),
                    "", "set_option Elab.async false", "", f"namespace {ns_base}.{next_tag}", "open LRATK2", "",
                    "def db : ClauseDB := .node none " + " ".join(f"{ns_base}.{next_tag}_S{r1}.shard" for r1 in range(4)),
                    "", f"end {ns_base}.{next_tag}", "",
                ]))
                build_order.append(snap_path)

                prev_proof_tag = f"{cur_snap_tag}_Proof"
                for r1 in range(4):
                    spr_path = os.path.join(sub_dir, f"{next_tag}_Proof_{r1}.lean")
                    spr_ns = f"{ns_base}.{next_tag}_Proof_{r1}"
                    imp_mods = [f"{mod_base}.CNF", f"{mod_base}.{cur_snap_tag}_S{r1}", f"{mod_base}.{prev_proof_tag}_{r1}", f"{mod_base}.{next_tag}_S{r1}"]
                    lines = [
                        *(f"import {m}" for m in imp_mods),
                        *(f"import {m}" for m in ep_chunk_mods),
                        "", "set_option Elab.async false", "", f"namespace {spr_ns}", "open LRATK2", "",
                    ]
                    prev_adds = " ++ ".join(chunk_a[k] for k in range(ep_start, ep_end))
                    lines.append(f"private def epAdds : List (Nat × Clause) := {prev_adds}")
                    lines.append(f"private theorem epAdds_sound : ∀ q ∈ epAdds, Entails {ns_base}.CNF.cnf q.2 := by")
                    first_k = ep_start
                    prev_h = chunk_sound[first_k]
                    prev_e = chunk_a[first_k]
                    for k in range(first_k + 1, ep_end):
                        nh = f"hadds_{k}"
                        lines.append(f"  have {nh} : ∀ q ∈ {prev_e} ++ {chunk_a[k]}, Entails {ns_base}.CNF.cnf q.2 := by")
                        lines.append("    intro q hq")
                        lines.append("    rcases List.mem_append.mp hq with hql | hqr")
                        lines.append(f"    · exact {prev_h} q hql")
                        lines.append(f"    · exact {chunk_sound[k]} q hqr")
                        prev_h = nh
                        prev_e = f"{prev_e} ++ {chunk_a[k]}"
                    lines.append(f"  exact {prev_h}")
                    lines.append("set_option maxHeartbeats 0 in set_option maxRecDepth 200000 in")
                    lines.append(
                        f"private theorem shard_sub : ClauseDB.isSubset {fuel - 1} {ns_base}.{next_tag}_S{r1}.shard "
                        f"(ClauseDB.insertShard 4 {r1} {fuel - 1} {ns_base}.{cur_snap_tag}_S{r1}.shard epAdds) = true := by decide +kernel"
                    )
                    lines.append(f"theorem shard_sound : DBSound {fuel - 1} {ns_base}.CNF.cnf {ns_base}.{next_tag}_S{r1}.shard :=")
                    lines.append(
                        f"  dbSound_of_isSubset {fuel - 1} shard_sub "
                        f"(dbSound_insertShard 4 {r1} {ns_base}.{prev_proof_tag}_{r1}.shard_sound epAdds_sound)"
                    )
                    lines.append("")
                    lines.append(f"end {spr_ns}")
                    _write_if_changed(spr_path, "\n".join(lines) + "\n")
                    build_order.append(spr_path)

                sp_path = os.path.join(sub_dir, f"{next_tag}_Proof.lean")
                _write_if_changed(sp_path, "\n".join([
                    f"import {mod_base}.CNF",
                    f"import {mod_base}.{next_tag}",
                    *(f"import {mod_base}.{next_tag}_Proof_{r1}" for r1 in range(4)),
                    "", "set_option Elab.async false", "", f"namespace {ns_base}.{next_tag}_Proof", "open LRATK2", "",
                    f"theorem db_sound : DBSound {fuel} {ns_base}.CNF.cnf {ns_base}.{next_tag}.db :=",
                    "  dbSound_node (fun _ h => by cases h) " + " ".join(f"{ns_base}.{next_tag}_Proof_{r1}.shard_sound" for r1 in range(4)),
                    "", f"end {ns_base}.{next_tag}_Proof", "",
                ]))
                build_order.append(sp_path)

            cur_snap_tag = next_tag
            cur_snap_db_expr = f"{ns_base}.{next_tag}.db"
            cur_snap_sound_expr = f"{ns_base}.{next_tag}_Proof.db_sound"

    # 4. Top-level entry file
    last_j = len(chunks) - 1
    last_ns = chunk_a[last_j].rsplit(".", 1)[0]
    kept_adds_cnt = sum(1 for a in actions if a[0] == "addRup")
    kept_hints_cnt = sum(action_hints(a) for a in actions if a[0] in ("addRup", "addEmpty"))
    top_lines = [
        f"import {mod_base}.CNF",
        f"import {chunk_mod[last_j]}",
        "", "set_option Elab.async false", "",
        "/-!",
        f"Generated by gen_lratk2.py for `{ns_base}` (LRATK2 sharded live-snapshot mode).",
        f"- CNF:  `{os.path.basename(args.cnf)}` (sha256: `{cnf_sha}`)",
        f"  clauses = {len(clauses)}, core_clauses = {len(core_clauses)}, max_var = {max_var}" +
        (f" (header: p cnf {hdr_vars} {hdr_clauses})" if hdr_vars is not None else ""),
        f"- LRAT: `{os.path.basename(args.lrat)}` (sha256: `{lrat_sha}`)",
        f"  orig: {orig_n_add} addRup, {orig_n_del} del, {orig_n_hints} hints, max_cid = {orig_max_cid}",
        f"  trimmed: {kept_adds_cnt} addRup, 0 del, {kept_hints_cnt} hints, compact max_cid = {compact_max_cid}",
        f"- Layout: chunks = {args.chunks}, epochs = {len(epochs)} ({[e for e in epochs]}), fuel = {fuel}, max_live = {max_live}, 4way = {use_4way_db}",
        "-/",
        "", f"namespace {ns_base}", "open LRATK2", "",
        f"def cnf : CNF := {ns_base}.CNF.cnf",
        f"theorem cnf_len : cnf.length = {len(clauses)} := {ns_base}.CNF.cnf_len",
    ]
    if clauses:
        top_lines.append(f"theorem cnf_head : cnf.head? = some {fmt_nat_list(clauses[0])} := {ns_base}.CNF.cnf_head")
        top_lines.append(f"theorem cnf_last : cnf.getLast? = some {fmt_nat_list(clauses[-1])} := {ns_base}.CNF.cnf_last")
    top_lines.extend([
        f"theorem unsat : cnf.Unsat := {last_ns}.unsat",
        "", f"end {ns_base}", "",
        f"#print axioms {ns_base}.unsat",
        f"#print axioms {ns_base}.cnf_len",
    ])
    _write_if_changed(args.out, "\n".join(top_lines) + "\n")
    build_order.append(args.out)

    order_path = os.path.join(sub_dir, "build_order.txt")
    _write_if_changed(order_path, "\n".join(build_order) + "\n")

    print(
        f"gen_lratk2.py: wrote sharded {args.out} ({len(build_order)} files, "
        f"chunks={args.chunks}, epochs={epochs}, fuel={fuel}, clauses={len(clauses)}, "
        f"core={len(core_clauses)}, hints={kept_hints_cnt}, max_live={max_live})"
    )
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Convert DIMACS CNF + LRAT (RUP-only) to Lean 4 LRATK2 instance.")
    ap.add_argument("--cnf", required=True, help="Input DIMACS CNF file")
    ap.add_argument("--lrat", required=True, help="Input LRAT file (text, RUP-only)")
    ap.add_argument("--name", required=True, help="Target Lean namespace name")
    ap.add_argument("--out", required=True, help="Output .lean file path")
    ap.add_argument("--mode", choices=["auto", "plain", "packed"], default="auto")
    ap.add_argument("--chunks", type=int, default=1)
    ap.add_argument("--fuel", default="auto")
    ap.add_argument("--word-chunk", type=int, default=256)
    ap.add_argument("--verify-python", action=argparse.BooleanOptionalAction, default=True)
    ap.add_argument("--trim", action=argparse.BooleanOptionalAction, default=True, help="Enable backward-cone trimming + core-only DB0")
    ap.add_argument("--emit-cnf-checks", action="store_true", help="Emit cnf_len and head/last spot-check theorems")
    ap.add_argument("--sharded", action="store_true", help="Emit modular sharded multi-file instance with live snapshots")
    ap.add_argument("--snap-max-adds", type=int, default=650, help="Max added clauses per epoch before snapshot")
    ap.add_argument("--chunks-per-file", type=int, default=4, help="Consecutive chunks to group per ChunkGrp file")
    ap.add_argument("--cnf-part-size", type=int, default=4096, help="Clauses per packed CNF shard file in sharded mode")
    ap.add_argument("--shard-db-threshold", type=int, default=3500, help="Switch DB0/Snap to 4-way sharding above this live clause count")
    args = ap.parse_args()

    clauses, cnf_max_var, hdr_vars, hdr_clauses = parse_dimacs(args.cnf)
    actions, orig_max_cid, lrat_max_var = parse_lrat(args.lrat)

    if args.verify_python:
        verify_rup_python(clauses, actions)

    orig_n_add = sum(1 for a in actions if a[0] == "addRup")
    orig_n_del = sum(1 for a in actions if a[0] == "del")
    orig_n_hints = sum(action_hints(a) for a in actions if a[0] in ("addRup", "addEmpty"))

    if args.trim:
        core_clauses, work_actions, core_indices, last_use_by_cid, max_cid = trim_lrat_cone(
            clauses, actions, emit_dels=False
        )
        if args.verify_python:
            verify_rup_python(core_clauses, work_actions)
    else:
        core_clauses = clauses
        work_actions = actions
        core_indices = list(range(len(clauses)))
        last_use_by_cid = {}
        for pos, a in enumerate(work_actions):
            if a[0] == "addRup":
                for h in a[3]:
                    last_use_by_cid[h] = pos
            elif a[0] == "addEmpty":
                for h in a[2]:
                    last_use_by_cid[h] = pos
        max_cid = orig_max_cid

    max_var = max(cnf_max_var, lrat_max_var)
    base = _compute_base(max_var, max(orig_max_cid, max_cid))

    if args.fuel == "auto":
        fuel = auto_fuel(max_cid)
    else:
        fuel = int(args.fuel)
        if fuel < 1:
            raise ValueError("--fuel must be >= 1")

    cnf_toks = encode_cnf_tokens(clauses)
    proof_toks = encode_proof_tokens(work_actions)
    total_toks = len(cnf_toks) + len(proof_toks)

    mode = args.mode
    if mode == "auto":
        mode = "plain" if total_toks < 5000 else "packed"

    cnf_sha = sha256_file(args.cnf)
    lrat_sha = sha256_file(args.lrat)

    if args.sharded:
        return emit_sharded_instance(
            args, clauses, core_clauses, core_indices, work_actions, last_use_by_cid,
            fuel, base, cnf_sha, lrat_sha, hdr_vars, hdr_clauses,
            max_var, orig_max_cid, max_cid, orig_n_add, orig_n_del, orig_n_hints,
        )

    use_core = args.trim and (len(core_clauses) < len(clauses) or work_actions != actions)
    n_add = sum(1 for a in work_actions if a[0] == "addRup")
    n_del = sum(1 for a in work_actions if a[0] == "del")
    n_hints = sum(action_hints(a) for a in work_actions if a[0] in ("addRup", "addEmpty"))

    lines: List[str] = []
    lines.append("import LRATK2.Sound")
    lines.append("")
    lines.append("set_option Elab.async false")
    lines.append("")
    lines.append("/-!")
    lines.append(f"Generated by gen_lratk2.py for `{args.name}`.")
    lines.append(f"- CNF:  `{os.path.basename(args.cnf)}` (sha256: `{cnf_sha}`)")
    lines.append(f"  clauses = {len(clauses)}, core_clauses = {len(core_clauses)}, max_var = {max_var}" +
                 (f" (header: p cnf {hdr_vars} {hdr_clauses})" if hdr_vars is not None else ""))
    lines.append(f"- LRAT: `{os.path.basename(args.lrat)}` (sha256: `{lrat_sha}`)")
    lines.append(f"  orig: {orig_n_add} addRup, {orig_n_del} del, {orig_n_hints} hints, max_cid = {orig_max_cid}")
    lines.append(f"  active: {n_add} addRup, {n_del} del, {n_hints} hints, max_cid = {max_cid}")
    lines.append(f"- Encoding: mode = `{mode}`, chunks = {args.chunks}, fuel = {fuel}" +
                 (f", base = {base}" if mode == "packed" else ""))
    lines.append("-/")
    lines.append("")
    lines.append(f"namespace {args.name}")
    lines.append("open LRATK2")
    lines.append("")

    if mode == "plain":
        emit_plain_cnf(lines, "cnf", clauses, args.word_chunk)
        if use_core:
            emit_plain_cnf(lines, "core", core_clauses, args.word_chunk)
    else:
        cnf_words = pack_tokens(cnf_toks, base, pad_tok=1)
        wname = emit_word_defs(lines, "cnf", cnf_words, args.word_chunk)
        lines.append(f"def cnf : CNF := decodeCNF {base} {wname}")
        if use_core:
            core_toks = encode_cnf_tokens(core_clauses)
            core_words = pack_tokens(core_toks, base, pad_tok=1)
            cwname = emit_word_defs(lines, "core", core_words, args.word_chunk)
            lines.append(f"def core : CNF := decodeCNF {base} {cwname}")
    lines.append("")

    if use_core:
        if args.emit_cnf_checks and clauses:
            lines.append("set_option maxHeartbeats 0 in set_option maxRecDepth 200000 in")
            lines.append(
                f"private theorem cnf_ok : checkCNFShard cnf core {len(clauses)} "
                f"true {fmt_nat_list(clauses[0])} true {fmt_nat_list(clauses[-1])} = true := by decide +kernel"
            )
            lines.append(f"theorem cnf_len : cnf.length = {len(clauses)} := checkCNFShard_len cnf_ok")
            lines.append(f"theorem cnf_head : cnf.head? = some {fmt_nat_list(clauses[0])} := checkCNFShard_head cnf_ok")
            lines.append(f"theorem cnf_last : cnf.getLast? = some {fmt_nat_list(clauses[-1])} := checkCNFShard_last cnf_ok")
            lines.append("theorem core_sub : isSubseq cnf core = true := checkCNFShard_sub cnf_ok")
        else:
            lines.append("set_option maxHeartbeats 0 in set_option maxRecDepth 200000 in")
            lines.append("theorem core_sub : isSubseq cnf core = true := by decide +kernel")
        lines.append("")
    elif args.emit_cnf_checks and clauses:
        lines.append("set_option maxHeartbeats 0 in set_option maxRecDepth 200000 in")
        lines.append(f"theorem cnf_len : cnf.length = {len(clauses)} := by decide +kernel")
        lines.append("set_option maxHeartbeats 0 in set_option maxRecDepth 200000 in")
        lines.append(f"theorem cnf_head : cnf.head? = some {fmt_nat_list(clauses[0])} := by decide +kernel")
        lines.append("set_option maxHeartbeats 0 in set_option maxRecDepth 200000 in")
        lines.append(f"theorem cnf_last : cnf.getLast? = some {fmt_nat_list(clauses[-1])} := by decide +kernel")
        lines.append("")

    DEFAULT_FUEL = 10
    if args.chunks <= 1:
        if mode == "plain":
            emit_plain_proof(lines, "proof", work_actions, args.word_chunk)
        else:
            proof_words = pack_tokens(proof_toks, base, pad_tok=0)
            pname = emit_word_defs(lines, "proof", proof_words, args.word_chunk)
            lines.append(f"def proof : Proof := decodeProof {base} {len(work_actions)} {pname}")
        lines.append("")
        lines.append("set_option maxHeartbeats 0 in set_option maxRecDepth 200000 in")
        if use_core:
            lines.append(f"private def db0 : ClauseDB := ClauseDB.ofCNF {fuel} core")
            lines.append(f"theorem checked : checkFinal {fuel} db0 proof = true := by decide +kernel")
            lines.append(f"theorem unsat : cnf.Unsat := checkFinal_sound {fuel} cnf db0 proof (dbSound_of_core {fuel} cnf core core_sub) checked")
        elif fuel == DEFAULT_FUEL:
            lines.append("theorem checked : check cnf proof = true := by decide +kernel")
            lines.append("theorem unsat : cnf.Unsat := check_sound cnf proof checked")
        else:
            lines.append(f"theorem checked : checkWithFuel {fuel} cnf proof = true := by decide +kernel")
            lines.append(f"theorem unsat : cnf.Unsat := checkWithFuel_sound {fuel} cnf proof checked")
    else:
        chunks = split_chunks(work_actions, args.chunks)
        for j, ch in enumerate(chunks):
            is_final = (j == len(chunks) - 1)
            if mode == "plain":
                emit_plain_proof(lines, f"p{j}", ch, args.word_chunk)
            else:
                ch_toks = encode_proof_tokens(ch)
                ch_words = pack_tokens(ch_toks, base, pad_tok=0)
                pname = emit_word_defs(lines, f"p{j}", ch_words, args.word_chunk)
                lines.append(f"def p{j} : Proof := decodeProof {base} {len(ch)} {pname}")
            if not is_final:
                ch_adds = [(a[1], a[2]) for a in ch if a[0] == "addRup"]
                if mode == "plain":
                    body = ", ".join(f"({cid}, {fmt_nat_list(c)})" for cid, c in ch_adds)
                    lines.append(f"def a{j} : List (Nat × Clause) := [{body}]")
                elif ch_adds:
                    a_words = pack_tokens(encode_adds_tokens(ch_adds), base, pad_tok=0)
                    aname = emit_word_defs(lines, f"a{j}", a_words, args.word_chunk)
                    lines.append(f"def a{j} : List (Nat × Clause) := decodeAdds {base} {aname}")
                else:
                    lines.append(f"def a{j} : List (Nat × Clause) := []")
        lines.append("")
        db_src = "core" if use_core else "cnf"
        lines.append(f"def db0 : ClauseDB := ClauseDB.ofCNF {fuel} {db_src}")
        lines.append("")
        lines.append("set_option maxHeartbeats 0 in set_option maxRecDepth 200000 in")
        lines.append(f"theorem chk0 : checkChunkAdds {fuel} db0 p0 a0 = true := by decide +kernel")
        lines.append("")
        for j in range(1, len(chunks)):
            is_final = (j == len(chunks) - 1)
            prev_expr = " ++ ".join(f"a{i}" for i in range(j))
            lines.append(f"def db{j} : ClauseDB := ClauseDB.insertList {fuel} db0 ({prev_expr})")
            lines.append("")
            lines.append("set_option maxHeartbeats 0 in set_option maxRecDepth 200000 in")
            if not is_final:
                lines.append(f"theorem chk{j} : checkChunkAdds {fuel} db{j} p{j} a{j} = true := by decide +kernel")
            else:
                lines.append(f"theorem chkFinal : checkFinal {fuel} db{j} p{j} = true := by decide +kernel")
            lines.append("")

        lines.append("theorem unsat : cnf.Unsat := by")
        if use_core:
            lines.append(f"  have h0 : DBSound {fuel} cnf db0 := dbSound_of_core {fuel} cnf core core_sub")
        else:
            lines.append(f"  have h0 : DBSound {fuel} cnf db0 := dbSound_ofCNF {fuel} cnf")
        lines.append(f"  have ha0 := checkChunkAdds_sound {fuel} cnf db0 p0 a0 h0 chk0")
        prev_proof = "ha0"
        prev_list = "a0"
        for j in range(1, len(chunks)):
            if j >= 2:
                new_proof = f"hprev{j-1}"
                lines.append(f"  have {new_proof} : ∀ q ∈ {prev_list} ++ a{j-1}, Entails cnf q.2 := by")
                lines.append("    intro q hq")
                lines.append("    rcases List.mem_append.mp hq with hql | hqr")
                lines.append(f"    · exact {prev_proof} q hql")
                lines.append(f"    · exact ha{j-1} q hqr")
                prev_proof = new_proof
                prev_list = f"{prev_list} ++ a{j-1}"
            lines.append(f"  have h{j} : DBSound {fuel} cnf db{j} := dbSound_insertList h0 {prev_proof}")
            if j < len(chunks) - 1:
                lines.append(f"  have ha{j} := checkChunkAdds_sound {fuel} cnf db{j} p{j} a{j} h{j} chk{j}")
            else:
                lines.append(f"  exact checkFinal_sound {fuel} cnf db{j} p{j} h{j} chkFinal")

    lines.append("")
    lines.append(f"end {args.name}")
    lines.append("")
    lines.append(f"#print axioms {args.name}.unsat")

    out_dir = os.path.dirname(args.out)
    if out_dir:
        os.makedirs(out_dir, exist_ok=True)
    _write_if_changed(args.out, "\n".join(lines) + "\n")

    print(
        f"gen_lratk2.py: wrote {args.out} "
        f"(mode={mode}, chunks={args.chunks}, fuel={fuel}, "
        f"clauses={len(clauses)}, core={len(core_clauses)}, actions={len(work_actions)}, hints={n_hints})"
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as e:
        print(f"gen_lratk2.py ERROR: {e}", file=sys.stderr)
        sys.exit(1)
