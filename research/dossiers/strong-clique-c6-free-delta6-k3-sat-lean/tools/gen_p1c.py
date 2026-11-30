#!/usr/bin/env python3
"""
Phase 1C code generator:
- Splits the 392 Stage 3b+ leaves (ordered strictly by String (<) leaf_id) into
  shards each having <= 60 leaves and <= 400 pruned core cuts (chunking any
  single leaf with > 400 cuts into <= 400-tuple submodules _p1, _p2, ...).
- Uses O(1) validLeafParamsArithD6 per shard, String.lt strictlySortedBy_flatten
  for O(n) Nodup, and shardBucketByN so every decide call has depth <= 80.
"""

import json
import os
import sys
from typing import Dict, List, Tuple

sys.path.insert(0, "/workspace/research/STRC6/d6sat/tools")
from d6_serializer import LeafSpecD6
from d6_specs import build_stage3b_specs

SRC_D6 = "/workspace/research/STRC6/d6sat/src/D6"
CACHE_PATH = "/tmp/D6SAT/p1/leaf_cache.json"
MANIFEST_PATH = "/tmp/D6SAT/p1/shards_manifest.json"
MAX_LEAVES_PER_SHARD = 60
MAX_CUTS_PER_FILE = 400


def lean_mode(spec: LeafSpecD6) -> str:
    if spec.kind == "unsplit":
        return ".unsplit"
    if spec.kind == "light":
        t2 = "true" if spec.use_t2m else "false"
        return f".light {spec.k11} {spec.k10} {spec.k01} {t2}"
    if spec.kind == "r12Light":
        return ".r12Light"
    raise ValueError(spec.kind)


def lean_tuple(t: Tuple[int, ...]) -> str:
    return f"({t[0]}, {t[1]}, {t[2]}, {t[3]}, {t[4]}, {t[5]})"


def format_cut_list(tuples: List[Tuple[int, ...]], indent: str = "  ") -> str:
    if not tuples:
        return "[]"
    lines = []
    for i in range(0, len(tuples), 5):
        chunk = ", ".join(lean_tuple(t) for t in tuples[i : i + 5])
        lines.append(indent + chunk)
    return "[\n" + ",\n".join(lines) + "\n]"


def clean_old_shards() -> None:
    for fn in os.listdir(SRC_D6):
        if (fn.startswith("CutsD6_s") or fn.startswith("EmitC6_D6_s")) and fn.endswith(".lean"):
            os.remove(os.path.join(SRC_D6, fn))


def main() -> None:
    with open(CACHE_PATH, "r", encoding="utf-8") as f:
        cache: Dict[str, dict] = json.load(f)

    specs = build_stage3b_specs()
    # build_stage3b_specs() is sorted strictly by leaf_key_d6, matching natListLt (specKey)
    specs_by_id = specs
    assert len(specs_by_id) == 392

    cuts_map: Dict[str, List[Tuple[int, ...]]] = {}
    for s in specs_by_id:
        ent = cache[s.leaf_id]
        assert ent["done"]
        cuts_map[s.leaf_id] = [tuple(int(x) for x in t) for t in ent["extra_cuts"]]

    shards: List[List[LeafSpecD6]] = []
    curr: List[LeafSpecD6] = []
    curr_cuts = 0
    for s in specs_by_id:
        nc = len(cuts_map[s.leaf_id])
        if nc > MAX_CUTS_PER_FILE:
            if curr:
                shards.append(curr)
                curr = []
                curr_cuts = 0
            shards.append([s])
            continue
        if curr and (len(curr) >= MAX_LEAVES_PER_SHARD or curr_cuts + nc > MAX_CUTS_PER_FILE):
            shards.append(curr)
            curr = []
            curr_cuts = 0
        curr.append(s)
        curr_cuts += nc
    if curr:
        shards.append(curr)

    clean_old_shards()

    shard_meta = []
    compile_modules: List[str] = []
    shards_by_n: Dict[int, List[str]] = {n: [] for n in range(7, 31)}

    for s_idx, sh in enumerate(shards, 1):
        sname = f"s{s_idx:02d}"
        mod_name = f"D6.CutsD6_{sname}"
        chunk_mods: List[str] = []

        cut_expr_by_id: Dict[str, str] = {}
        inline_cut_defs: List[str] = []
        for s in sh:
            if sname not in shards_by_n[s.n]:
                shards_by_n[s.n].append(sname)
            lid = s.leaf_id
            cts = cuts_map[lid]
            if not cts:
                cut_expr_by_id[lid] = "[]"
            elif len(cts) <= MAX_CUTS_PER_FILE:
                cname = f"cuts_{lid}"
                inline_cut_defs.append(
                    f"def {cname} : List C6Tuple :=\n{format_cut_list(cts)}\n"
                )
                cut_expr_by_id[lid] = cname
            else:
                parts: List[str] = []
                p_idx = 0
                for off in range(0, len(cts), MAX_CUTS_PER_FILE):
                    p_idx += 1
                    sub_cts = cts[off : off + MAX_CUTS_PER_FILE]
                    p_mod = f"D6.CutsD6_{sname}_p{p_idx}"
                    p_path = os.path.join(SRC_D6, f"CutsD6_{sname}_p{p_idx}.lean")
                    p_var = f"cuts_{lid}_p{p_idx}"
                    with open(p_path, "w", encoding="utf-8") as pf:
                        pf.write("module\n\npublic import D6.CNFCore_D6\n\n")
                        pf.write("namespace D6\n\n@[expose] public section\n\n")
                        pf.write(f"def {p_var} : List C6Tuple :=\n{format_cut_list(sub_cts)}\n\n")
                        pf.write("end\n\nend D6\n")
                    chunk_mods.append(p_mod)
                    compile_modules.append(p_mod)
                    parts.append(p_var)
                cname = f"cuts_{lid}"
                inline_cut_defs.append(
                    f"def {cname} : List C6Tuple :=\n  " + " ++ ".join(parts) + "\n"
                )
                cut_expr_by_id[lid] = cname

        sh_path = os.path.join(SRC_D6, f"CutsD6_{sname}.lean")
        with open(sh_path, "w", encoding="utf-8") as sf:
            sf.write("module\n\npublic import D6.LeafParamsD6\n")
            for cm in chunk_mods:
                sf.write(f"public import {cm}\n")
            sf.write("\nnamespace D6\n\n@[expose] public section\n\n")
            for cd in inline_cut_defs:
                sf.write(cd + "\n")

            sf.write(f"def leavesD6_{sname} : List LeafD6 := [\n")
            for idx_in, s in enumerate(sh):
                sep = "," if idx_in + 1 < len(sh) else ""
                ce = cut_expr_by_id[s.leaf_id]
                sf.write(
                    f"  {{ n := {s.n}, r0 := {s.r0}, mode := {lean_mode(s)}, extraCuts := {ce} }}{sep}\n"
                )
            sf.write("]\n\n")

            sf.write(f"def specsD6_{sname} : List (Nat × Nat × LeafModeD6) := [\n")
            for idx_in, s in enumerate(sh):
                sep = "," if idx_in + 1 < len(sh) else ""
                sf.write(f"  ({s.n}, {s.r0}, {lean_mode(s)}){sep}\n")
            sf.write("]\n\n")

            sf.write(
                f"theorem leavesD6_{sname}_length : leavesD6_{sname}.length = {len(sh)} := rfl\n\n"
            )
            sf.write(
                f"theorem leavesD6_{sname}_specs :\n"
                f"    leavesD6_{sname}.map (fun l => (l.n, l.r0, l.mode)) = specsD6_{sname} := rfl\n\n"
            )
            sf.write(
                f"theorem specsD6_{sname}_keys_ne : specsD6_{sname}.map specKey ≠ [] := by decide\n\n"
            )
            sf.write(
                f"theorem specsD6_{sname}_sorted :\n"
                f"    strictlySortedBy natListLt (specsD6_{sname}.map specKey) = true := by decide\n\n"
            )
            sf.write(
                f"theorem leavesD6_{sname}_valid :\n"
                f"    ∀ leaf ∈ leavesD6_{sname}, ValidLeafParamsD6 6 21 leaf := fun _ hl =>\n"
                f"  validLeafParamsD6_of_arith\n"
                f"    (List.all_eq_true.mp (by decide : leavesD6_{sname}.all validLeafParamsArithD6 = true) _ hl)\n\n"
            )
            sf.write("end\n\nend D6\n")
        compile_modules.append(mod_name)

        em_path = os.path.join(SRC_D6, f"EmitC6_D6_{sname}.lean")
        with open(em_path, "w", encoding="utf-8") as ef:
            ef.write(
                f"import D6.EmitCore_D6\n"
                f"import D6.CutsD6_{sname}\n\n"
                f"open D6\n\n"
                f"#eval emitShardD6 leavesD6_{sname}\n"
            )

        shard_meta.append({
            "shard": sname,
            "module": mod_name,
            "symbol": f"leavesD6_{sname}",
            "emit_file": f"D6/EmitC6_D6_{sname}.lean",
            "chunk_modules": chunk_mods,
            "leaf_count": len(sh),
            "cut_count": sum(len(cuts_map[s.leaf_id]) for s in sh),
            "leaf_ids": [s.leaf_id for s in sh],
        })

    # Write D6/LeavesD6_Data.lean
    leaves_data_path = os.path.join(SRC_D6, "LeavesD6_Data.lean")
    with open(leaves_data_path, "w", encoding="utf-8") as lf:
        lf.write("module\n\n")
        for m in shard_meta:
            lf.write(f"public import {m['module']}\n")
        lf.write(
            "\n/-\n"
            "# D6.LeavesD6_Data\n\n"
            "Exact 392-leaf table (`leavesD6List`), length/nodup/DIMACS-validity proofs,\n"
            "and pure-`Init` shallow-depth coverage theorems for `r0 = 6..12`.\n"
            "-/\n\n"
            "namespace D6\n\n"
            "@[expose] public section\n\n"
        )
        concat_leaves = " ++\n  ".join(m["symbol"] for m in shard_meta)
        concat_specs = " ++\n  ".join(f"specsD6_{m['shard']}" for m in shard_meta)
        lf.write(f"def leavesD6List : List LeafD6 :=\n  {concat_leaves}\n\n")
        lf.write(f"def specsD6List : List (Nat × Nat × LeafModeD6) :=\n  {concat_specs}\n\n")

        lf.write(
            "theorem leavesD6List_specs :\n"
            "    leavesD6List.map (fun l => (l.n, l.r0, l.mode)) = specsD6List := by\n"
            "  unfold leavesD6List specsD6List\n"
            "  simp only [List.map_append,\n"
        )
        for idx_m, m in enumerate(shard_meta):
            sep = "," if idx_m + 1 < len(shard_meta) else ""
            lf.write(f"    leavesD6_{m['shard']}_specs{sep}\n")
        lf.write("  ]\n\n")

        lf.write("theorem leavesD6List_length : leavesD6List.length = 392 := by\n")
        lf.write("  unfold leavesD6List\n")
        lf.write("  simp only [List.length_append,\n")
        for idx_m, m in enumerate(shard_meta):
            sep = "," if idx_m + 1 < len(shard_meta) else ""
            lf.write(f"    leavesD6_{m['shard']}_length{sep}\n")
        lf.write("  ]\n\n")

        lf.write(
            "private theorem mem_append_valid {a b : List LeafD6}\n"
            "    (ha : ∀ x ∈ a, ValidLeafParamsD6 6 21 x)\n"
            "    (hb : ∀ x ∈ b, ValidLeafParamsD6 6 21 x) :\n"
            "    ∀ x ∈ a ++ b, ValidLeafParamsD6 6 21 x := fun x hx =>\n"
            "  (List.mem_append.mp hx).elim (ha x) (hb x)\n\n"
        )
        valid_expr = f"leavesD6_{shard_meta[0]['shard']}_valid"
        for m in shard_meta[1:]:
            valid_expr = f"mem_append_valid ({valid_expr}) leavesD6_{m['shard']}_valid"
        lf.write(
            "theorem leavesD6List_valid_params :\n"
            "    ∀ leaf ∈ leavesD6List, ValidLeafParamsD6 6 21 leaf :=\n"
            f"  {valid_expr}\n\n"
        )
        lf.write(
            "theorem cnfD6List_valid :\n"
            "    ∀ leaf ∈ leavesD6List, ValidCNF (cnfD6NumVars leaf) (cnfD6 leaf) :=\n"
            "  fun _ hl => cnfD6_valid (leavesD6List_valid_params _ hl)\n\n"
        )

        # Nodup via flatten of shard specKey lists (pure Nat, depth <= 60!)
        lf.write("private def keyBuckets : List (List (List Nat)) := [\n")
        for idx_m, m in enumerate(shard_meta):
            sep = "," if idx_m + 1 < len(shard_meta) else ""
            lf.write(f"  specsD6_{m['shard']}.map specKey{sep}\n")
        lf.write("]\n\n")

        lf.write(
            "private theorem keyBuckets_flatten_eq :\n"
            "    keyBuckets.flatten = specsD6List.map specKey := by\n"
            "  unfold keyBuckets specsD6List\n"
            "  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.append_assoc]\n\n"
        )
        lf.write(
            "private theorem keyBuckets_adj_sorted :\n"
            "    strictlySortedAdj natListLt keyBuckets = true := by decide\n\n"
        )
        lf.write(
            "theorem specsD6List_nodup : specsD6List.Nodup := by\n"
            "  have hmem : ∀ xs ∈ keyBuckets, xs ≠ [] ∧ strictlySortedBy natListLt xs = true := by\n"
            "    intro xs hxs\n"
            "    simp only [keyBuckets, List.mem_cons, List.not_mem_nil, or_false] at hxs\n"
            "    rcases hxs with " + " | ".join(["rfl"] * len(shard_meta)) + "\n"
        )
        for m in shard_meta:
            lf.write(f"    · exact ⟨specsD6_{m['shard']}_keys_ne, specsD6_{m['shard']}_sorted⟩\n")
        lf.write(
            "  have hflat : strictlySortedBy natListLt keyBuckets.flatten = true :=\n"
            "    strictlySortedBy_flatten keyBuckets hmem keyBuckets_adj_sorted\n"
            "  rw [keyBuckets_flatten_eq] at hflat\n"
            "  have hkeys_nd : (specsD6List.map specKey).Nodup :=\n"
            "    strictlySortedBy_nodup natListLt_irrefl natListLt_trans hflat\n"
            "  exact list_nodup_of_map specKey hkeys_nd\n\n"
        )
        lf.write(
            "theorem leavesD6Id_nodup : (leavesD6List.map leafIdD6).Nodup := by\n"
            "  have hid_eq : leavesD6List.map leafIdD6 = specsD6List.map specId := by\n"
            "    rw [← leavesD6List_specs, List.map_map]\n"
            "    exact List.map_congr_left fun _ _ => rfl\n"
            "  rw [hid_eq]\n"
            "  exact list_nodup_of_map_inj specId (fun _ _ => specId_inj) specsD6List_nodup\n\n"
        )
        lf.write(
            "theorem leavesD6List_nodup : leavesD6List.Nodup :=\n"
            "  list_nodup_of_map leafIdD6 leavesD6Id_nodup\n\n"
        )

        lf.write(
            "theorem spec_mem_leavesD6List {n r0 : Nat} {mode : LeafModeD6}\n"
            "    (h : (n, r0, mode) ∈ specsD6List) :\n"
            "    ∃ leaf ∈ leavesD6List, leaf.n = n ∧ leaf.r0 = r0 ∧ leaf.mode = mode := by\n"
            "  rw [← leavesD6List_specs, List.mem_map] at h\n"
            "  rcases h with ⟨leaf, hl, heq⟩\n"
            "  injection heq with hn hr\n"
            "  injection hr with hr0 hm\n"
            "  exact ⟨leaf, hl, hn, hr0, hm⟩\n\n"
        )

        # Bucket lookup by n (<= 3 shards per n, max 60 items each!)
        lf.write("private theorem mem_append_left_right {α : Type} {a b : List α} {x : α}\n")
        lf.write("    (h : x ∈ a ∨ x ∈ b) : x ∈ a ++ b := List.mem_append.mpr h\n\n")
        for idx_m, m in enumerate(shard_meta):
            sh = m["shard"]
            lf.write(f"private theorem mem_{sh}_specs {{s : Nat × Nat × LeafModeD6}} (h : s ∈ specsD6_{sh}) : s ∈ specsD6List := by\n")
            lf.write("  unfold specsD6List\n  simp only [List.mem_append]\n")
            # Direct tree proof: left-associative `++`
            # Build path of `.inl` / `.inr` indices to `idx_m` inside left-associated chain of len(shard_meta) items
            # Total items = M; node 0 is leftmost: (M-1) .inl's; item i (i>=1) is (M-1-i) .inl's then .inr!
            M = len(shard_meta)
            path = ("Or.inl (" * (M - 1 - idx_m)) + (("Or.inr " if idx_m > 0 else "") + "h") + (")" * (M - 1 - idx_m))
            lf.write(f"  exact {path}\n\n")

        lf.write("def shardBucketByN : Nat → List (List (Nat × Nat × LeafModeD6))\n")
        for n in range(7, 31):
            lst = ", ".join(f"specsD6_{sh}" for sh in shards_by_n[n])
            lf.write(f"  | {n} => [{lst}]\n")
        lf.write("  | _ => []\n\n")

        lf.write(
            "private theorem shardBucketByN_mem {n : Nat} {s : Nat × Nat × LeafModeD6}\n"
            "    (h : (shardBucketByN n).any (fun sh => sh.any fun q => decide (q = s)) = true) :\n"
            "    s ∈ specsD6List := by\n"
            "  rcases List.any_eq_true.mp h with ⟨sh, hsh_mem, hq⟩\n"
            "  rcases List.any_eq_true.mp hq with ⟨q, hq_mem, hq_eq⟩\n"
            "  simp only [decide_eq_true_eq] at hq_eq\n"
            "  subst hq_eq\n"
        )
        for n in range(7, 31):
            sh_list = shards_by_n[n]
            lf.write(f"  by_cases hn{n} : n = {n}\n")
            lf.write(f"  · subst hn{n}\n")
            lf.write("    simp only [shardBucketByN, List.mem_cons, List.not_mem_nil, or_false] at hsh_mem\n")
            if len(sh_list) == 1:
                lf.write(f"    rw [hsh_mem] at hq_mem; exact mem_{sh_list[0]}_specs hq_mem\n")
            else:
                cases_str = " | ".join(["rfl"] * len(sh_list))
                lf.write(f"    rcases hsh_mem with {cases_str}\n")
                for sh in sh_list:
                    lf.write(f"    · exact mem_{sh}_specs hq_mem\n")
        lf.write("  unfold shardBucketByN at hsh_mem\n")
        lf.write("  split at hsh_mem <;> simp_all\n\n")

        def write_r_band_decide(
            thm_name: str,
            r0_val: int,
            prof_sum: int,
            ranges: List[Tuple[int, int]],
            extra_cond: str = "",
            extra_proof: str = "",
        ) -> None:
            # Generate helper decidable chunks of <= 6 values of n so kernel depth <= 80!
            extra_arg = "" if not extra_cond else f"    ({extra_cond})\n"
            lf.write(
                f"theorem {thm_name} {{n k11 k10 k01 : Nat}} (h1 : {ranges[0][0]} ≤ n) (h2 : n ≤ {ranges[-1][1]})\n"
                f"{extra_arg}"
                f"    (hsum : k11 + k10 + k01 = {prof_sum}) (hd0 : k11 + k10 ≤ 5) (hd1 : k11 + k01 ≤ 5) (hord : k01 ≤ k10) :\n"
                f"    (n, {r0_val}, LeafModeD6.light k11 k10 k01 (decide (k11 = 0 ∧ n ≤ 24))) ∈ specsD6List := by\n"
            )
            lf.write("  have hgo : (shardBucketByN n).any (fun sh => sh.any fun q =>\n")
            lf.write(f"      decide (q = (n, {r0_val}, LeafModeD6.light k11 k10 k01 (decide (k11 = 0 ∧ n ≤ 24))))) = true := by\n")
            for idx_r, (lo, hi) in enumerate(ranges):
                ln = hi - lo + 1
                ind_lvl = 4 + 2 * idx_r
                ind = " " * ind_lvl
                if idx_r + 1 < len(ranges):
                    lf.write(f"{ind}by_cases hr{idx_r} : n ≤ {hi}\n")
                    ind2 = ind + "· "
                    ind_body = ind + "  "
                elif len(ranges) > 1:
                    ind_prev = " " * (4 + 2 * (idx_r - 1))
                    ind2 = ind_prev + "· "
                    ind_body = ind_prev + "  "
                else:
                    ind2 = ind
                    ind_body = ind
                cond_extra_b = "" if not extra_cond else " ∧ " + ("i ≤ maxOr9Bool a b c" if r0_val == 9 else "(2 ≤ a → i = 0)")
                cond_extra_p = "" if not extra_cond else (", h2'" if r0_val == 9 else ", fun h => by have := hk11 h; omega")
                lf.write(
                    f"{ind2}have hall : (List.range {ln}).all (fun i => (List.range 6).all fun a => (List.range 6).all fun b =>\n"
                    f"{ind_body}  let c := {prof_sum} - a - b; if a + b ≤ 5 ∧ a + c ≤ 5 ∧ c ≤ b ∧ a + b + c = {prof_sum}{cond_extra_b} then\n"
                    f"{ind_body}    (shardBucketByN ({lo} + i)).any fun sh => sh.any fun q =>\n"
                    f"{ind_body}      decide (q = ({lo} + i, {r0_val}, LeafModeD6.light a b c (decide (a = 0 ∧ {lo} + i ≤ 24))))\n"
                    f"{ind_body}  else true) = true := by decide\n"
                    f"{ind_body}have hi := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall (n - {lo}) (List.mem_range.mpr (by omega))) k11 (List.mem_range.mpr (by omega))) k10 (List.mem_range.mpr (by omega))\n"
                    f"{ind_body}dsimp only at hi\n"
                    f"{ind_body}have hc : {prof_sum} - k11 - k10 = k01 := by omega\n"
                    f"{ind_body}have hnp : {lo} + (n - {lo}) = n := by omega\n"
                    f"{ind_body}rw [hc, if_pos ⟨hd0, hd1, hord, hsum{cond_extra_p}⟩, hnp] at hi\n"
                    f"{ind_body}exact hi\n"
                )
                if idx_r + 1 < len(ranges):
                    if idx_r + 2 == len(ranges):
                        pass
                    else:
                        lf.write(f"{ind}·\n")
            lf.write("  exact shardBucketByN_mem hgo\n\n")

        lf.write("theorem spec_r6_unsplit_mem {n : Nat} (h1 : 7 ≤ n) (h2 : n ≤ 22) :\n")
        lf.write("    (n, 6, LeafModeD6.unsplit) ∈ specsD6List := by\n")
        lf.write("  have hgo : (shardBucketByN n).any (fun sh => sh.any fun q => decide (q = (n, 6, LeafModeD6.unsplit))) = true := by\n")
        for idx_r, (lo, hi) in enumerate([(7, 14), (15, 22)]):
            ln = hi - lo + 1
            pre = f"    by_cases hr{idx_r} : n ≤ {hi}\n    · " if idx_r == 0 else "    · "
            ind = "      "
            lf.write(
                f"{pre}have hall : (List.range {ln}).all (fun i => (shardBucketByN ({lo} + i)).any fun sh => sh.any fun q => decide (q = ({lo} + i, 6, LeafModeD6.unsplit))) = true := by decide\n"
                f"{ind}have hi := List.all_eq_true.mp hall (n - {lo}) (List.mem_range.mpr (by omega))\n"
                f"{ind}have hnp : {lo} + (n - {lo}) = n := by omega\n"
                f"{ind}rw [hnp] at hi; exact hi\n"
            )
        lf.write("  exact shardBucketByN_mem hgo\n\n")

        lf.write("theorem spec_r7_unsplit_mem {n : Nat} (h : (7 ≤ n ∧ n ≤ 11) ∨ (22 ≤ n ∧ n ≤ 26)) :\n")
        lf.write("    (n, 7, LeafModeD6.unsplit) ∈ specsD6List := by\n")
        lf.write("  have hgo : (shardBucketByN n).any (fun sh => sh.any fun q => decide (q = (n, 7, LeafModeD6.unsplit))) = true := by\n")
        lf.write("    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩\n")
        for lo, hi in [(7, 11), (22, 26)]:
            ln = hi - lo + 1
            lf.write(
                f"    · have hall : (List.range {ln}).all (fun i => (shardBucketByN ({lo} + i)).any fun sh => sh.any fun q => decide (q = ({lo} + i, 7, LeafModeD6.unsplit))) = true := by decide\n"
                f"      have hi := List.all_eq_true.mp hall (n - {lo}) (List.mem_range.mpr (by omega))\n"
                f"      have hnp : {lo} + (n - {lo}) = n := by omega\n"
                f"      rw [hnp] at hi; exact hi\n"
            )
        lf.write("  exact shardBucketByN_mem hgo\n\n")

        write_r_band_decide("spec_r7_light_mem", 7, 5, [(12, 16), (17, 21)])
        write_r_band_decide("spec_r8_light_mem", 8, 6, [(8, 12), (13, 17), (18, 22), (23, 26), (27, 30)])

        lf.write("def maxOr9Bool (k11 k10 k01 : Nat) : Nat :=\n")
        lf.write("  if k11 = 0 ∧ k10 = 4 ∧ k01 = 3 then 5\n")
        lf.write("  else if k11 = 0 ∧ k10 = 5 ∧ k01 = 2 then 4\n")
        lf.write("  else if k11 = 1 ∧ k10 = 4 ∧ k01 = 2 then 3\n")
        lf.write("  else if k11 = 1 ∧ k10 = 3 ∧ k01 = 3 then 2\n")
        lf.write("  else if k11 = 2 ∧ k10 = 3 ∧ k01 = 2 then 1\n")
        lf.write("  else 0\n\n")

        lf.write(
            "theorem spec_r9_light_mem {n k11 k10 k01 : Nat} (h1 : 9 ≤ n) (h2 : n - 9 ≤ maxOr9Bool k11 k10 k01)\n"
            "    (hsum : k11 + k10 + k01 = 7) (hd0 : k11 + k10 ≤ 5) (hd1 : k11 + k01 ≤ 5) (hord : k01 ≤ k10) :\n"
            "    (n, 9, LeafModeD6.light k11 k10 k01 (decide (k11 = 0 ∧ n ≤ 24))) ∈ specsD6List := by\n"
            "  have hmax_le : maxOr9Bool k11 k10 k01 ≤ 5 := by\n"
            "    unfold maxOr9Bool; split; omega; split; omega; split; omega; split; omega; split; omega; omega\n"
            "  have hall : (List.range 6).all (fun i => (List.range 6).all fun a => (List.range 6).all fun b =>\n"
            "      let c := 7 - a - b; if a + b ≤ 5 ∧ a + c ≤ 5 ∧ c ≤ b ∧ a + b + c = 7 ∧ i ≤ maxOr9Bool a b c then\n"
            "        (shardBucketByN (9 + i)).any fun sh => sh.any fun q =>\n"
            "          decide (q = (9 + i, 9, LeafModeD6.light a b c (decide (a = 0 ∧ 9 + i ≤ 24))))\n"
            "      else true) = true := by decide\n"
            "  have hi := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall (n - 9) (List.mem_range.mpr (by omega))) k11 (List.mem_range.mpr (by omega))) k10 (List.mem_range.mpr (by omega))\n"
            "  dsimp only at hi\n"
            "  have hc : 7 - k11 - k10 = k01 := by omega\n"
            "  have hnp : 9 + (n - 9) = n := by omega\n"
            "  rw [hc, if_pos ⟨hd0, hd1, hord, hsum, h2⟩, hnp] at hi\n"
            "  exact shardBucketByN_mem hi\n\n"
        )

        write_r_band_decide("spec_r10_light_mem", 10, 8, [(10, 12)], extra_cond="hk11 : 2 ≤ k11 → n = 10")
        write_r_band_decide("spec_r11_light_mem", 11, 9, [(11, 13)])

        lf.write("theorem spec_r12_light_mem {n : Nat} (h1 : 12 ≤ n) (h2 : n ≤ 13) :\n")
        lf.write("    (n, 12, LeafModeD6.r12Light) ∈ specsD6List := by\n")
        lf.write("  have hall : (List.range 2).all (fun i => (shardBucketByN (12 + i)).any fun sh => sh.any fun q => decide (q = (12 + i, 12, LeafModeD6.r12Light))) = true := by decide\n")
        lf.write("  have hi := List.all_eq_true.mp hall (n - 12) (List.mem_range.mpr (by omega))\n")
        lf.write("  have hnp : 12 + (n - 12) = n := by omega\n")
        lf.write("  rw [hnp] at hi; exact shardBucketByN_mem hi\n\n")

        lf.write("end\n\nend D6\n")

    manifest = {
        "shard_count": len(shards),
        "compile_modules": compile_modules,
        "shards": shard_meta,
        "total_leaves": sum(m["leaf_count"] for m in shard_meta),
        "total_cuts": sum(m["cut_count"] for m in shard_meta),
    }
    with open(MANIFEST_PATH, "w", encoding="utf-8") as mf:
        json.dump(manifest, mf, indent=2)
    print(
        f"[gen_p1c] Generated {len(shards)} shards ({len(compile_modules)} Cut modules + LeavesD6_Data + {len(shards)} Emitters), "
        f"{manifest['total_leaves']} leaves, {manifest['total_cuts']} cuts",
        flush=True,
    )


if __name__ == "__main__":
    main()
