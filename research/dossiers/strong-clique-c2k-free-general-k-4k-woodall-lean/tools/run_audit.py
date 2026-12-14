#!/usr/bin/env python3
"""Cold replay + Verification Gates V1-V6 for the KGLow Lean 4 formalization."""

import argparse
import glob
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from typing import Dict, List, Tuple

ROOT = "/workspace/research/STRC6/kglow"
SRC_ROOT = os.path.join(ROOT, "src")
AUDIT_DIR = os.path.join(ROOT, "audit")
TOOLS_DIR = os.path.join(ROOT, "tools")
KGEN_ROOT = "/workspace/research/STRC6/kgen"
KGEN_SRC_ROOT = os.path.join(KGEN_ROOT, "src")
RUNNER = "/workspace/research/STRC6/run_low_lean_candidate_v3.sh"
LEAN = "/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"

sys.path.insert(0, TOOLS_DIR)
from compile_kglow import KGEN_REUSED_21  # noqa: E402
from lean_build import build_lean_env  # noqa: E402
import check_port_diff  # noqa: E402

KGLOW_MODULES: List[str] = [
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
    "KGLow.Stability_Parametric",
    "KGLow.Main",
    "KGLow.Sanity_HairyK",
    "KGLow.StabilityUnique_Iso",
    "KGLow.StabilityUnique",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_AXIOM_THEOREMS = [
    "KGLow.woodall_thm4_cycles",
    "KGLow.woodall_thm4_c2kfree",
    "KGLow.strongClique_bipartite_cut_le_sharp",
    "KGLow.common_neighbors_ge_of_nonadj_sharp",
    "KGLow.no3T_master_ineq",
    "KGLow.no3T_subset_compl_bound",
    "KGLow.smallT_refute",
    "KGLow.smallT_extremal_structure",
    "KGLow.largeT_cpw_bound_slack",
    "KGLow.c2kfree_strongClique_le_of_woodall",
    "KGLow.c2kfree_strongClique_stability_of_woodall",
    "KGLow.c8free_n_le_15_edges_le_75",
    "KGLow.c8free_strongClique_le_d14",
    "KGLow.c8free_strongClique_le_maxDegree_d14",
    "KGLow.c8free_strongClique_stability_d15",
    "KGLow.c8free_strongClique_unique_d15",
    "KGLow.c2kfree_strongClique_le",
    "KGLow.c2kfree_strongClique_le_4k_sub_2",
    "KGLow.c2kfree_strongClique_le_max_form",
    "KGLow.c2kfree_strongClique_le_maxDegree",
    "KGLow.c2kfree_strongClique_le_fin",
    "KGLow.hairyKDelta_sharp",
    "KGLow.hairyKDelta_attains_theoremR1",
    "KGLow.boundary_k3_d10",
    "KGLow.boundary_k4_d14",
    "KGLow.boundary_k8_d30",
    "KGLow.boundary_k9_d34",
    "KGLow.boundary_k10_d40",
    "KGLow.empty_graph_nonvacuity",
    "KGLow.c2kfree_strongClique_stability",
    "KGLow.c2kfree_strongClique_unique_extremal",
    "KGLow.c2kfree_strongClique_unique_4k_sub_1",
]

HYGIENE_RE = re.compile(
    r"\b(sorry|admit|axiom|native_decide|ofReduceBool|trustCompiler|unsafe|partial|"
    r"implemented_by|extern|csimp|opaque|debug|ring|linarith|nlinarith|push_cast|interval_cases)\b"
    r"|Finset\.[Ss]ort\b|^\s*set_option\b|^\s*local\s+instance\b|import\s+Mathlib\.Tactic|import\s+Mathlib$|#eval",
    re.M,
)

NO_CLASSICAL_HEADLINE_FILES = [
    "Main_Parametric.lean",
    "Main.lean",
    "Sanity_HairyK.lean",
    "Stability_Parametric.lean",
    "StabilityUnique_Iso.lean",
    "StabilityUnique.lean",
]

NO_DECIDABLE_EQ_THEOREMS = [
    "c2kfree_strongClique_le_of_woodall",
    "c2kfree_strongClique_le_4k_sub_2_of_woodall",
    "c2kfree_strongClique_le_max_of_woodall",
    "c2kfree_strongClique_le_maxDegree_of_woodall",
    "c2kfree_strongClique_le_fin_of_woodall",
    "c8free_strongClique_le_d14",
    "c8free_strongClique_le_maxDegree_d14",
    "c2kfree_strongClique_le",
    "c2kfree_strongClique_le_4k_sub_2",
    "c2kfree_strongClique_le_max_form",
    "c2kfree_strongClique_le_maxDegree",
    "c2kfree_strongClique_le_fin",
    "hairyKDelta_sharp",
    "hairyKDelta_attains_theoremR1",
    "empty_graph_nonvacuity",
    "c2kfree_strongClique_unique_extremal",
    "c2kfree_strongClique_unique_4k_sub_1",
    "c8free_strongClique_unique_d15",
]


def run_cmd(cmd: List[str], cwd: str = ROOT, env: Dict[str, str] = None) -> Tuple[int, str, str]:
    p = subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True)
    return p.returncode, p.stdout, p.stderr


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 16)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def collect_olean_hashes(root_dir: str, prefix: str = "") -> Dict[str, str]:
    out: Dict[str, str] = {}
    for p in sorted(glob.glob(os.path.join(root_dir, "**", "*.olean"), recursive=True)):
        rel = os.path.relpath(p, root_dir)
        out[prefix + rel] = sha256_file(p)
    return out


def strip_lean_comments(txt: str) -> str:
    txt = re.sub(r"/-.*?-/", "", txt, flags=re.S)
    return re.sub(r"--[^\n]*", "", txt)


def hygiene_matches(path: str) -> List[str]:
    with open(path, "r", encoding="utf-8") as f:
        txt = strip_lean_comments(f.read())
    return [m.group(0) for m in HYGIENE_RE.finditer(txt)]


def run_lean_standalone(
    lean_file: str,
    mod_name: str,
    setup_out: str,
    kglow_olean: str,
    kgen_olean: str,
) -> Tuple[int, str, str]:
    rc, out, err = run_cmd(
        [
            "python3",
            "-B",
            os.path.join(TOOLS_DIR, "gen_setup.py"),
            "--file",
            lean_file,
            "--mod",
            mod_name,
            "--out",
            setup_out,
            "--extra-olean-dir",
            kglow_olean,
            "--extra-olean-dir",
            kgen_olean,
            "--src-root",
            SRC_ROOT,
            "--src-root",
            KGEN_SRC_ROOT,
        ]
    )
    if rc != 0:
        return rc, out, err
    env = build_lean_env([kglow_olean, kgen_olean])
    return run_cmd(
        [
            RUNNER,
            "600",
            LEAN,
            "-j1",
            "-M",
            "1400",
            "-s",
            "65536",
            "-DElab.async=false",
            f"--setup={setup_out}",
            lean_file,
        ],
        env=env,
    )


def compile_mod_list(
    mods: List[str],
    olean_root: str,
    extra_olean_dirs: List[str],
    setup_root: str,
    progress_md: str,
    phase: str,
) -> List[Dict]:
    results = []
    for idx, mod in enumerate(mods, 1):
        cmd = [
            "python3",
            "-B",
            os.path.join(TOOLS_DIR, "compile_kglow.py"),
            "--phase",
            phase,
            "--need",
            "600",
            "--olean-root",
            olean_root,
            "--setup-root",
            setup_root,
            "--progress-md",
            progress_md,
        ]
        for ed in extra_olean_dirs:
            cmd.extend(["--extra-olean-dir", ed])
        cmd.append(mod)
        rc, out, err = run_cmd(cmd)
        print(out.rstrip())
        if err.strip():
            print("STDERR:", err.rstrip(), file=sys.stderr)
        if rc != 0:
            raise RuntimeError(f"Compilation failed on {mod} (rc={rc})")
        if "warning:" in out.lower() or "error:" in out.lower() or "sorryAx" in out:
            raise RuntimeError(f"Compiler warning/error on {mod}:\n{out}")
        m = re.search(r"VmHWM=([0-9.]+)MiB ru_maxrss=([0-9.]+)MiB pass=([0-9.]+)MiB", out)
        if not m:
            raise RuntimeError(f"Missing memory telemetry line on {mod}: {out}")
        vmhwm, rumax, pass_mib = float(m.group(1)), float(m.group(2)), float(m.group(3))
        if pass_mib > 1000.0:
            raise RuntimeError(f"OVER_1000MIB on {mod}: pass={pass_mib} MiB")
        results.append(
            {
                "idx": idx,
                "mod": mod,
                "vmhwm_mib": vmhwm,
                "ru_maxrss_mib": rumax,
                "pass_mib": pass_mib,
            }
        )
    return results


def gate_v2_axioms(audit_work: str, kglow_olean: str, kgen_olean: str) -> None:
    print("=== Gate V2: CheckAxioms ===")
    rc, out, err = run_lean_standalone(
        os.path.join(AUDIT_DIR, "CheckAxioms.lean"),
        "CheckAxioms",
        os.path.join(audit_work, "CheckAxioms.setup.json"),
        kglow_olean,
        kgen_olean,
    )
    print(out.rstrip())
    if err.strip():
        print(err.rstrip())
    if rc != 0:
        raise RuntimeError(f"CheckAxioms.lean failed (rc={rc})")
    seen: Dict[str, List[str]] = {}
    for line in out.splitlines():
        m = re.match(r"^'([^']+)' depends on axioms: \[(.*)\]$", line.strip())
        if m:
            axs = [x.strip() for x in m.group(2).split(",") if x.strip()]
            seen[m.group(1)] = axs
        elif "does not depend on any axioms" in line:
            m2 = re.match(r"^'([^']+)' does not depend on any axioms", line.strip())
            if m2:
                seen[m2.group(1)] = []
    for thm in EXPECTED_AXIOM_THEOREMS:
        if thm not in seen:
            raise RuntimeError(f"Missing theorem in CheckAxioms output: {thm}")
        bad = [a for a in seen[thm] if a not in ALLOWED_AXIOMS]
        if bad:
            raise RuntimeError(f"Disallowed axioms on {thm}: {bad}")
    print(f"[PASS] V2 CheckAxioms: {len(EXPECTED_AXIOM_THEOREMS)} theorems verified clean.")


def gate_v3_hygiene() -> Dict[str, int]:
    print("=== Gate V3: LOC, Hygiene, E1 Purity, Cleanliness, Frozen KGen ===")
    loc_map: Dict[str, int] = {}
    for p in sorted(glob.glob(os.path.join(SRC_ROOT, "**", "*.lean"), recursive=True)):
        rel = os.path.relpath(p, SRC_ROOT)
        with open(p, "r", encoding="utf-8") as f:
            raw = f.read()
        n = len(raw.splitlines())
        loc_map[rel] = n
        if n > 395:
            raise RuntimeError(f"LOC limit >395 exceeded: {rel} ({n} lines)")
        hits = hygiene_matches(p)
        if hits:
            raise RuntimeError(f"Hygiene violations in {rel}: {hits}")

    # E1: No `open scoped Classical` in public headline files (and only inside ClassicalBridge in K4_KST_N15)
    for fn in NO_CLASSICAL_HEADLINE_FILES:
        txt = strip_lean_comments(open(os.path.join(SRC_ROOT, "KGLow", fn)).read())
        if "open scoped Classical" in txt:
            raise RuntimeError(f"E1 violation: `open scoped Classical` found in {fn}")
    audit_txt = strip_lean_comments(open(os.path.join(AUDIT_DIR, "AuditTypes.lean")).read())
    if "open scoped Classical" in audit_txt:
        raise RuntimeError("E1 violation: `open scoped Classical` found in AuditTypes.lean")
    k4_txt = strip_lean_comments(open(os.path.join(SRC_ROOT, "KGLow", "K4_KST_N15.lean")).read())
    k4_stripped = re.sub(r"section ClassicalBridge.*?end ClassicalBridge", "", k4_txt, flags=re.S)
    if "open scoped Classical" in k4_stripped:
        raise RuntimeError("E1 violation: `open scoped Classical` outside ClassicalBridge in K4_KST_N15.lean")

    # E1: Verify [DecidableEq absent from non-stability public signatures
    all_src_text = "\n".join(
        strip_lean_comments(open(p).read())
        for p in sorted(glob.glob(os.path.join(SRC_ROOT, "KGLow", "*.lean")))
    )
    for thm in NO_DECIDABLE_EQ_THEOREMS:
        m = re.search(rf"theorem\s+{re.escape(thm)}\b(.*?):=\s*(?:by|[^\n]+)", all_src_text, flags=re.S)
        assert m, f"Could not locate theorem {thm} for E1 signature scan"
        if "DecidableEq" in m.group(1):
            raise RuntimeError(f"E1 violation: DecidableEq in signature of {thm}")

    # Check zero leaked artifacts in kglow/
    bad_arts = []
    for p in glob.glob(os.path.join(ROOT, "**", "*"), recursive=True):
        if p.endswith(".olean") or ".ir" in os.path.basename(p) or p.endswith(".setup.json"):
            bad_arts.append(p)
    if bad_arts:
        raise RuntimeError(f"Build artifacts leaked into kglow/: {bad_arts}")

    # Check frozen KGen source immutability
    rc, out, err = run_cmd(["sha256sum", "-c", "HASHES.sha256"], cwd=KGEN_ROOT)
    if rc != 0:
        raise RuntimeError(f"Frozen kgen checksum failure:\n{out}\n{err}")

    print(
        f"[PASS] V3: {len(loc_map)} files <=395 LOC (max={max(loc_map.values())}), "
        "0 hygiene hits, E1 pure signatures OK, 0 leaked artifacts, kgen 33/33 unchanged."
    )
    return loc_map


def gate_v4_port_diff() -> None:
    print("=== Gate V4: Port-Diff Audit ===")
    rc, out, err = run_cmd(["python3", "-B", os.path.join(TOOLS_DIR, "check_port_diff.py")])
    print(out.rstrip())
    if rc != 0:
        raise RuntimeError(f"check_port_diff.py failed:\n{out}\n{err}")


def gate_v5_audit_types(audit_work: str, kglow_olean: str, kgen_olean: str) -> None:
    print("=== Gate V5: AuditTypes ===")
    rc, out, err = run_lean_standalone(
        os.path.join(AUDIT_DIR, "AuditTypes.lean"),
        "AuditTypes",
        os.path.join(audit_work, "AuditTypes.setup.json"),
        kglow_olean,
        kgen_olean,
    )
    if out.strip():
        print(out.rstrip())
    if rc != 0:
        raise RuntimeError(f"AuditTypes.lean failed (rc={rc}):\n{out}\n{err}")
    if "warning:" in out.lower() or "error:" in out.lower():
        raise RuntimeError(f"AuditTypes.lean emitted diagnostics:\n{out}")
    print("[PASS] V5 AuditTypes: all exported pure-Mathlib signatures verified cleanly.")


def gate_v6_tamper_suite(audit_work: str, kglow_olean: str, kgen_olean: str) -> None:
    print("=== Gate V6: Adversarial Tamper Suite T1-T6 ===")
    tamper_dir = os.path.join(audit_work, "tamper")
    os.makedirs(tamper_dir, exist_ok=True)

    # T1: strengthened bound rejected by c2kfree_strongClique_le AND falsified by hairyKDelta_sharp (3, 10)
    t1a = os.path.join(tamper_dir, "T1a.lean")
    with open(t1a, "w") as f:
        f.write(
            "module\nimport KGLow.Main\n"
            "example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]\n"
            "    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : KGLow.threshR1 k ≤ Δ) (hmax : G.maxDegree ≤ Δ)\n"
            "    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)\n"
            "    (C : Finset (Sym2 V)) (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)\n"
            "    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),\n"
            "      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :\n"
            "    C.card ≤ (2 * k - 1) * (Δ - k + 1) - 1 :=\n"
            "  KGLow.c2kfree_strongClique_le G hk hΔ hmax hC2k C hC_sub hC_dist\n"
        )
    rc, _, _ = run_lean_standalone(
        t1a, "T1a", os.path.join(tamper_dir, "T1a.setup.json"), kglow_olean, kgen_olean
    )
    assert rc != 0, "T1a unexpectedly passed!"

    t1b = os.path.join(tamper_dir, "T1b.lean")
    with open(t1b, "w") as f:
        f.write(
            "module\nimport KGLow.Sanity_HairyK\n"
            "example (h : ∀ {N k Δ : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],\n"
            "    3 ≤ k → KGLow.threshR1 k ≤ Δ → G.maxDegree ≤ Δ →\n"
            "    (¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k) →\n"
            "    ∀ (C : Finset (Sym2 (Fin N))), (∀ e ∈ C, e ∈ G.edgeSet) →\n"
            "    (∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),\n"
            "      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) →\n"
            "    C.card ≤ (2 * k - 1) * (Δ - k + 1) - 1) : False := by\n"
            "  have hs := KGLow.hairyKDelta_sharp 3 10 (by omega) (by omega)\n"
            "  have hle := h (KGLow.hairyKDelta 3 10) (by omega) (by decide) hs.1.le hs.2.1\n"
            "    (KGLow.hairyKDelta 3 10).edgeFinset hs.2.2.1 hs.2.2.2.1\n"
            "  have h40 := hs.2.2.2.2\n"
            "  omega\n"
        )
    rc, out, err = run_lean_standalone(
        t1b, "T1b", os.path.join(tamper_dir, "T1b.setup.json"), kglow_olean, kgen_olean
    )
    assert rc == 0, f"T1b refutation failed:\n{out}\n{err}"
    print("[PASS] T1: strengthened bound rejected AND refuted by hairyKDelta_sharp 3 10.")

    # T2: weaken threshold f(k) -> f(k) - 1 across EVERY threshR1 / k=4 module (must fail ONLY via Type mismatch!)
    t2_probes = [
        (
            "T2_Main",
            "module\nimport KGLow.Main\n"
            "example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]\n"
            "    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : KGLow.threshR1 k - 1 ≤ Δ) (hmax : G.maxDegree ≤ Δ)\n"
            "    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)\n"
            "    (C : Finset (Sym2 V)) (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)\n"
            "    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),\n"
            "      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) : C.card ≤ (2 * k - 1) * (Δ - k + 1) :=\n"
            "  KGLow.c2kfree_strongClique_le G hk hΔ hmax hC2k C hC_sub hC_dist\n",
        ),
        (
            "T2_Main_Parametric",
            "module\nimport KGLow.Main_Parametric\n"
            "example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]\n"
            "    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : KGLow.threshR1 k - 1 ≤ Δ) (hW : KGLow.WoodallThm4Prop k)\n"
            "    (hmax : G.maxDegree ≤ Δ)\n"
            "    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)\n"
            "    (C : Finset (Sym2 V)) (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)\n"
            "    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),\n"
            "      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) : C.card ≤ (2 * k - 1) * (Δ - k + 1) :=\n"
            "  KGLow.c2kfree_strongClique_le_of_woodall G hk hΔ hW hmax hC2k C hC_sub hC_dist\n",
        ),
        (
            "T2_K4_KST_N15",
            "module\nimport KGLow.K4_KST_N15\n"
            "example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]\n"
            "    {Δ : ℕ} (hΔ : 13 ≤ Δ) (hmax : G.maxDegree ≤ Δ)\n"
            "    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)\n"
            "    (C : Finset (Sym2 V)) (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)\n"
            "    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),\n"
            "      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) : C.card ≤ 7 * (Δ - 3) :=\n"
            "  KGLow.c8free_strongClique_le_d14 G hΔ hmax hC8 C hC_sub hC_dist\n",
        ),
        (
            "T2_Staircase_Arith",
            "module\nimport KGLow.Staircase_Arith\n"
            "example {k Δ T u : ℕ} (hk : 3 ≤ k) (hΔ : KGLow.threshR1 k - 1 ≤ Δ)\n"
            "    (hT : T ≤ k - 2) (hu : u ≤ k - 1) :\n"
            "    u * Δ + T * (2 * T + 1) + (Δ - KGLow.threshR1 k) + (8 * k - 7) ≤ (2 * k - 1) * (Δ - k + 1) :=\n"
            "  KGLow.lemma7_1_strict_deficit hk hΔ hT hu\n",
        ),
        (
            "T2_Staircase_Ham",
            "module\nimport KGLow.Staircase_Ham\n"
            "example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]\n"
            "    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : KGLow.threshR1 k - 1 ≤ Δ) (hC2k : KGen.IsC2kFree G k)\n"
            "    (C : Finset (Sym2 V)) (hC : KGen.CCKP43M.IsStrongCliqueSet G C)\n"
            "    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ) (hU : U.card = 2 * k - 1)\n"
            "    (hT : KGen.compHalfSum (KGen.edgeInducedGraph G C hC.1) U = 0)\n"
            "    (u : Fin U.card → V) (hu_mem : ∀ a, u a ∈ U) (hu_inj : Function.Injective u)\n"
            "    (hu_valid : KGLow.IsStaircaseValid k Δ (KGLow.scoreF G C U Δ) u)\n"
            "    (δ : ℕ) (hC_low : (2 * k - 1) * (Δ - k + 1) + 1 ≤ C.card + δ) :\n"
            "    δ ≠ 0 ∧ (KGLow.complEdges G U).card = 0 :=\n"
            "  KGLow.smallT_case_b0_d0 G hk hΔ hC2k C hC U hdeg hU hT u hu_mem hu_inj hu_valid δ hC_low\n",
        ),
        (
            "T2_Staircase_Case2Lower",
            "module\nimport KGLow.Staircase_Case2Lower\n"
            "example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]\n"
            "    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : KGLow.threshR1 k - 1 ≤ Δ)\n"
            "    (C : Finset (Sym2 V)) (hC : KGen.CCKP43M.IsStrongCliqueSet G C)\n"
            "    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)\n"
            "    {d : ℕ} (hdk : d ≤ k - 1) (hU : U.card = 2 * k - 1 - d)\n"
            "    (hT : KGen.compHalfSum (KGen.edgeInducedGraph G C hC.1) U ≤ d)\n"
            "    (δ : ℕ) (hδ : δ = 0 ∨ δ = Δ - KGLow.threshR1 k)\n"
            "    (hC_low : (2 * k - 1) * (Δ - k + 1) + 1 ≤ C.card + δ)\n"
            "    (L_U : List V) (hL_nd : L_U.Nodup) (hL_len : L_U.length = U.card)\n"
            "    (hL_mem : ∀ x, x ∈ L_U ↔ x ∈ U)\n"
            "    (hL_pair : L_U.Pairwise (fun x y => KGLow.scoreF G C U Δ x ≤ KGLow.scoreF G C U Δ y))\n"
            "    {m : ℕ} (hm_lt : m < U.card) (j : ℕ) (hj : j ≤ m)\n"
            "    (hbad : max (Δ - 2 * k + 2) (Δ - k - 2 * j) < KGLow.scoreF G C U Δ (L_U[m - j]'(by omega))) :\n"
            "    KGLow.lowerZ k (KGLow.threshR1 k) 0 d (U.card - m) j ≤\n"
            "      2 * ((KGLow.complEdges G (L_U.take (m - j)).toFinset).card : ℤ) :=\n"
            "  KGLow.case2_lowerZ_bound G hk hΔ C hC U hdeg hdk hU hT δ hδ hC_low L_U hL_nd hL_len hL_mem hL_pair hm_lt j hj hbad\n",
        ),
        (
            "T2_Staircase_Case2a",
            "module\nimport KGLow.Staircase_Case2a\n"
            "example {k d b m j : ℕ} (hk : 3 ≤ k) (hdk : d ≤ k - 1) (hb1 : 1 ≤ b)\n"
            "    (hm1 : 1 ≤ m) (hm_le : m ≤ 2 * k - 1 - d) (hb_eq : b = (2 * k - 1 - d) - m) (hj : j ≤ m) :\n"
            "    (((2 * k - 1 - m) * (m - 1) : ℕ) : ℤ) <\n"
            "      KGLow.lowerZ (k : ℤ) ((KGLow.threshR1 k - 1 : ℕ) : ℤ) 0 (d : ℤ) (b : ℤ) (j : ℤ) :=\n"
            "  KGLow.case2_lemma74 k d b m j hk hdk hb1 hm1 hm_le hb_eq hj\n",
        ),
        (
            "T2_Staircase_Case2b",
            "module\nimport KGLow.Staircase_Case2b\n"
            "example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]\n"
            "    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : KGLow.threshR1 k - 1 ≤ Δ) (hC2k : KGen.IsC2kFree G k)\n"
            "    (C : Finset (Sym2 V)) (hC : KGen.CCKP43M.IsStrongCliqueSet G C)\n"
            "    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)\n"
            "    {d b m j : ℕ} (hdk : d ≤ k - 1) (hU : U.card = 2 * k - 1 - d)\n"
            "    (hb_eq : b = U.card - m) (hb1 : 1 ≤ b) (hm3 : 3 ≤ m) (hm_le : m ≤ U.card) (hj : j ≤ m)\n"
            "    (L_U : List V) (hL_nd : L_U.Nodup) (hL_len : L_U.length = U.card) (hL_mem : ∀ x, x ∈ L_U ↔ x ∈ U)\n"
            "    (hm_valid : KGLow.IsStaircaseValid k Δ (KGLow.scoreF G C U Δ) (fun i : Fin m => L_U[i.1]'(Nat.lt_of_lt_of_le i.isLt (hL_len ▸ hm_le))))\n"
            "    (hlow0 : KGLow.lowerZ (k : ℤ) (KGLow.threshR1 k : ℤ) 0 (d : ℤ) (b : ℤ) (j : ℤ) ≤\n"
            "      2 * ((KGLow.complEdges G (L_U.take (m - j)).toFinset).card : ℤ)) : False :=\n"
            "  KGLow.case2b_refute G hk hΔ hC2k C hC U hdeg hdk hU hb_eq hb1 hm3 hm_le hj L_U hL_nd hL_len hL_mem hm_valid hlow0\n",
        ),
        (
            "T2_Staircase_Case2",
            "module\nimport KGLow.Staircase_Case2\n"
            "example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]\n"
            "    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : KGLow.threshR1 k - 1 ≤ Δ) (hC2k : KGen.IsC2kFree G k)\n"
            "    (C : Finset (Sym2 V)) (hC : KGen.CCKP43M.IsStrongCliqueSet G C)\n"
            "    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)\n"
            "    {d : ℕ} (hdk : d ≤ k - 1) (hU : U.card = 2 * k - 1 - d)\n"
            "    (hT : KGen.compHalfSum (KGen.edgeInducedGraph G C hC.1) U ≤ d)\n"
            "    (δ : ℕ) (hδ : δ = 0 ∨ δ = Δ - KGLow.threshR1 k)\n"
            "    (hC_low : (2 * k - 1) * (Δ - k + 1) + 1 ≤ C.card + δ)\n"
            "    (L_U : List V) (hL_nd : L_U.Nodup) (hL_len : L_U.length = U.card)\n"
            "    (hL_mem : ∀ x, x ∈ L_U ↔ x ∈ U)\n"
            "    (hL_pair : L_U.Pairwise (fun x y => KGLow.scoreF G C U Δ x ≤ KGLow.scoreF G C U Δ y))\n"
            "    {m : ℕ} (hm_lt : m < U.card)\n"
            "    (hm_valid : KGLow.IsStaircaseValid k Δ (KGLow.scoreF G C U Δ) (fun i : Fin m => L_U[i.1]'(Nat.lt_of_lt_of_le i.isLt (hL_len ▸ hm_lt.le))))\n"
            "    (a₀ : Fin (m + 1))\n"
            "    (ha₀_bad : max (Δ - 2 * k + 2) (Δ - k - 2 * (m - a₀.1)) <\n"
            "      KGLow.scoreF G C U Δ (L_U[a₀.1]'(Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le a₀.isLt (Nat.succ_le_of_lt hm_lt)) hL_len.symm.le))) : False :=\n"
            "  KGLow.smallT_case_b_pos G hk hΔ hC2k C hC U hdeg hdk hU hT δ hδ hC_low L_U hL_nd hL_len hL_mem hL_pair hm_lt hm_valid a₀ ha₀_bad\n",
        ),
        (
            "T2_Staircase_Refute",
            "module\nimport KGLow.Staircase_Refute\n"
            "example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]\n"
            "    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : KGLow.threshR1 k - 1 ≤ Δ) (hC2k : KGen.IsC2kFree G k)\n"
            "    (C : Finset (Sym2 V)) (hC : KGen.CCKP43M.IsStrongCliqueSet G C)\n"
            "    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)\n"
            "    (hUT : U.card + KGen.compHalfSum (KGen.edgeInducedGraph G C hC.1) U ≤ 2 * k - 1)\n"
            "    (hT : KGen.compHalfSum (KGen.edgeInducedGraph G C hC.1) U ≤ k - 2)\n"
            "    (hC_low : (2 * k - 1) * (Δ - k + 1) + 1 ≤ C.card) : False :=\n"
            "  KGLow.smallT_refute G hk hΔ hC2k C hC U hdeg hUT hT hC_low\n",
        ),
        (
            "T2_Sanity_HairyK",
            "module\nimport KGLow.Sanity_HairyK\n"
            "example (k Δ : ℕ) (hk : 3 ≤ k) (hΔ : KGLow.threshR1 k - 1 ≤ Δ) :\n"
            "    (KGLow.hairyKDelta k Δ).edgeFinset.card = (2 * k - 1) * (Δ - k + 1) ∧\n"
            "    (KGLow.hairyKDelta k Δ).edgeFinset.card ≤ (2 * k - 1) * ((KGLow.hairyKDelta k Δ).maxDegree - k + 1) :=\n"
            "  KGLow.hairyKDelta_attains_theoremR1 k Δ hk hΔ\n",
        ),
        (
            "T2_Stability_Parametric",
            "module\nimport KGLow.Stability_Parametric\n"
            "example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]\n"
            "    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : KGLow.threshR1 k ≤ Δ) (hW : KGLow.WoodallThm4Prop k)\n"
            "    (hmax : G.maxDegree ≤ Δ) (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)\n"
            "    (C : Finset (Sym2 V)) (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)\n"
            "    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),\n"
            "      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)\n"
            "    (hbig : (2 * k - 2) * Δ - (2 * k - 1) * (k - 1) + (KGLow.threshR1 k + 1) ≤ C.card) :\n"
            "    ∃ U : Finset V, U.card = 2 * k - 1 ∧ (∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.Adj u v) ∧\n"
            "      (∀ e ∈ C, ∃ u ∈ U, u ∈ e) ∧ (∀ w : V, w ∉ U → (U.filter fun u => G.Adj u w).card ≤ 1) ∧\n"
            "      (∀ u ∈ U, (Finset.univ.filter fun w => w ∉ U ∧ s(u, w) ∈ C).card ≤ Δ - (2 * k - 2)) :=\n"
            "  KGLow.c2kfree_strongClique_stability_of_woodall G hk hΔ hW hmax hC2k C hC_sub hC_dist hbig\n",
        ),
        (
            "T2_StabilityUnique",
            "module\nimport KGLow.StabilityUnique\n"
            "example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]\n"
            "    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : KGLow.threshR1 k ≤ Δ) (hmax : G.maxDegree ≤ Δ)\n"
            "    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)\n"
            "    (C : Finset (Sym2 V)) (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)\n"
            "    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),\n"
            "      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) (heq : C.card = (2 * k - 1) * (Δ - k + 1)) :\n"
            "    Nonempty (((SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).induce {v : V | ∃ w, s(v, w) ∈ C}) ≃g\n"
            "      KGLow.hairyKDelta k Δ) :=\n"
            "  KGLow.c2kfree_strongClique_unique_extremal G hk hΔ hmax hC2k C hC_sub hC_dist heq\n",
        ),
    ]
    for pname, psrc in t2_probes:
        tp = os.path.join(tamper_dir, f"{pname}.lean")
        with open(tp, "w") as f:
            f.write(psrc)
        rc, out, err = run_lean_standalone(
            tp, pname, os.path.join(tamper_dir, f"{pname}.setup.json"), kglow_olean, kgen_olean
        )
        assert rc != 0 and "type mismatch" in (out + err).lower(), (
            f"{pname} did not fail with expected type mismatch (rc={rc}):\n{out}\n{err}"
        )
    print(f"[PASS] T2: weakened threshold (f(k) - 1, d=13 for k=4) rejected across all {len(t2_probes)} threshold-using modules.")

    # T3: dropped hC2k rejected AND K_{11} at Δ=10 exceeds 5 * (10 - 3 + 1) = 40 (55 > 40)
    t3a = os.path.join(tamper_dir, "T3a.lean")
    with open(t3a, "w") as f:
        f.write(
            "module\nimport KGLow.Main\n"
            "example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]\n"
            "    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : KGLow.threshR1 k ≤ Δ) (hmax : G.maxDegree ≤ Δ)\n"
            "    (C : Finset (Sym2 V)) (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)\n"
            "    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),\n"
            "      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :\n"
            "    C.card ≤ (2 * k - 1) * (Δ - k + 1) :=\n"
            "  KGLow.c2kfree_strongClique_le G hk hΔ hmax C hC_sub hC_dist\n"
        )
    rc, _, _ = run_lean_standalone(
        t3a, "T3a", os.path.join(tamper_dir, "T3a.setup.json"), kglow_olean, kgen_olean
    )
    assert rc != 0, "T3a unexpectedly passed!"

    t3b = os.path.join(tamper_dir, "T3b.lean")
    with open(t3b, "w") as f:
        f.write(
            "module\nimport KGLow.Main\n"
            "open SimpleGraph\n"
            "example : ¬ ((⊤ : SimpleGraph (Fin 11)).edgeFinset.card ≤ 5 * (10 - 3 + 1)) ∧\n"
            "    (⊤ : SimpleGraph (Fin 11)).maxDegree ≤ 10 := by\n"
            "  have hdeg : ∀ v : Fin 11, (⊤ : SimpleGraph (Fin 11)).degree v = 10 := fun v => by\n"
            "    have hnbr : (⊤ : SimpleGraph (Fin 11)).neighborFinset v = Finset.univ.erase v := by\n"
            "      ext w; simp [ne_comm]\n"
            "    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]\n"
            "  have hmax : (⊤ : SimpleGraph (Fin 11)).maxDegree ≤ 10 :=\n"
            "    SimpleGraph.maxDegree_le_of_forall_degree_le _ 10 fun v => (hdeg v).le\n"
            "  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (⊤ : SimpleGraph (Fin 11))\n"
            "  have htot : ∑ v : Fin 11, (⊤ : SimpleGraph (Fin 11)).degree v = 11 * 10 := by\n"
            "    rw [Finset.sum_congr rfl fun v _ => hdeg v, Finset.sum_const, Finset.card_fin, smul_eq_mul]\n"
            "  refine ⟨by omega, hmax⟩\n"
        )
    rc, out, err = run_lean_standalone(
        t3b, "T3b", os.path.join(tamper_dir, "T3b.setup.json"), kglow_olean, kgen_olean
    )
    assert rc == 0, f"T3b counterexample failed:\n{out}\n{err}"
    print("[PASS] T3: dropped hC2k rejected AND K_11 violates bound (55 > 40).")

    # T4: tampered hairyKDelta_sharp edge count (+1) rejected
    t4 = os.path.join(tamper_dir, "T4.lean")
    with open(t4, "w") as f:
        f.write(
            "module\nimport KGLow.Sanity_HairyK\n"
            "example : (KGLow.hairyKDelta 3 10).edgeFinset.card = 41 :=\n"
            "  (KGLow.hairyKDelta_sharp 3 10 (by omega) (by omega)).2.2.2.2\n"
        )
    rc, _, _ = run_lean_standalone(
        t4, "T4", os.path.join(tamper_dir, "T4.setup.json"), kglow_olean, kgen_olean
    )
    assert rc != 0, "T4 unexpectedly passed!"
    print("[PASS] T4: tampered edge count (+1) rejected by Lean kernel.")

    # T5: inject sorry into Staircase_Refute & K4_P7Free -> caught by hygiene + sorryAx, zero Woodall in K4_KST_N15
    t5_sr = os.path.join(tamper_dir, "Staircase_Refute_sorry.lean")
    orig_sr = open(os.path.join(SRC_ROOT, "KGLow", "Staircase_Refute.lean")).read()
    idx_s = orig_sr.index("theorem smallT_refute")
    idx_col = orig_sr.index(": False :=\n", idx_s)
    tampered_sr = orig_sr[: idx_col + len(": False :=\n")] + "  sorry\nend\nend KGLow\n"
    with open(t5_sr, "w") as f:
        f.write(tampered_sr)
    assert hygiene_matches(t5_sr), "T5 hygiene failed to catch sorry in Staircase_Refute!"

    t5_p7 = os.path.join(tamper_dir, "K4_P7Free_sorry.lean")
    orig_p7 = open(os.path.join(SRC_ROOT, "KGLow", "K4_P7Free.lean")).read()
    idx_p = orig_p7.index("theorem c8free_n_le_15_edges_le_75")
    idx_peq = orig_p7.index(":= by\n", idx_p)
    tampered_p7 = orig_p7[: idx_peq + 6] + "  sorry\nend\nend KGLow\n"
    with open(t5_p7, "w") as f:
        f.write(tampered_p7)
    assert hygiene_matches(t5_p7), "T5 hygiene failed to catch sorry in K4_P7Free!"

    t5_olean = os.path.join(tamper_dir, "olean")
    t5_setup = os.path.join(tamper_dir, "setup")
    shutil.copytree(kglow_olean, t5_olean, dirs_exist_ok=True)
    # Remove ALL Woodall_*.olean to verify K4_KST_N15 has zero Woodall dependency, and drop targets
    for wf in glob.glob(os.path.join(t5_olean, "KGLow", "Woodall_*.olean")):
        os.remove(wf)
    for drop in [
        "KGLow/Staircase_Refute.olean",
        "KGLow/K4_P7Free.olean",
        "KGLow/K4_KST_N15.olean",
        "KGLow/Main.olean",
        "KGLow/Sanity_HairyK.olean",
        "KGLow/Stability_Parametric.olean",
        "KGLow/StabilityUnique_Iso.olean",
        "KGLow/StabilityUnique.olean",
    ]:
        p = os.path.join(t5_olean, drop)
        if os.path.exists(p):
            os.remove(p)

    for mod_name, override in [
        ("KGLow.Staircase_Refute", t5_sr),
        ("KGLow.K4_P7Free", t5_p7),
        ("KGLow.K4_KST_N15", ""),
    ]:
        cmd = [
            "python3",
            "-B",
            os.path.join(TOOLS_DIR, "compile_kglow.py"),
            "--phase",
            "T5",
            "--need",
            "600",
            "--olean-root",
            t5_olean,
            "--extra-olean-dir",
            t5_olean,
            "--extra-olean-dir",
            kgen_olean,
            "--setup-root",
            t5_setup,
            "--progress-md",
            os.path.join(tamper_dir, "T5_PROGRESS.md"),
        ]
        if override:
            cmd.extend(["--src-override", override])
        cmd.append(mod_name)
        rc, out, err = run_cmd(cmd)
        assert rc == 0, f"T5 compile failed on {mod_name}:\n{out}\n{err}"

    t5_check = os.path.join(tamper_dir, "T5_Check.lean")
    with open(t5_check, "w") as f:
        f.write(
            "module\nimport KGLow.Staircase_Refute\nimport KGLow.K4_KST_N15\n"
            "#print axioms KGLow.smallT_refute\n#print axioms KGLow.c8free_strongClique_le_d14\n"
        )
    rc, out, err = run_lean_standalone(
        t5_check, "T5_Check", os.path.join(tamper_dir, "T5_Check.setup.json"), t5_olean, kgen_olean
    )
    assert rc == 0 and out.count("sorryAx") >= 2, f"T5 failed to report sorryAx on both:\n{out}\n{err}"
    print("[PASS] T5: sorry in Staircase_Refute & K4_P7Free caught (sorryAx) with zero Woodall_*.olean present.")

    # T6: unauthorized edit to Sanity_HairyK & StabilityUnique_Iso rejected by check_port_diff
    t6_san = os.path.join(tamper_dir, "Sanity_tamper.lean")
    orig_san = open(os.path.join(SRC_ROOT, "KGLow", "Sanity_HairyK.lean")).read()
    with open(t6_san, "w") as f:
        f.write(orig_san.replace("hairyKDelta_coreVerts_card", "hairyKDelta_coreVerts_tampered", 1))
    ok1, _ = check_port_diff.check_sanity_hairyk(t6_san)
    assert not ok1, "T6 check_port_diff unexpectedly accepted Sanity_HairyK tamper!"

    t6_iso = os.path.join(tamper_dir, "Iso_tamper.lean")
    orig_iso = open(os.path.join(SRC_ROOT, "KGLow", "StabilityUnique_Iso.lean")).read()
    with open(t6_iso, "w") as f:
        f.write(orig_iso.replace("hφ_inj", "hφ_inj_tampered", 1))
    ok2, _ = check_port_diff.check_stability_unique_iso(t6_iso)
    assert not ok2, "T6 check_port_diff unexpectedly accepted StabilityUnique_Iso tamper!"
    print("[PASS] T6: unauthorized edits rejected by check_port_diff.")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--write-hashes", action="store_true", help="Write HASHES.sha256 and OLEAN_HASHES_build.sha256")
    ap.add_argument("--out-dir", default=os.environ.get("OUT", "/tmp/KGLOW_AUDIT"), help="Empty target dir for cold replay")
    args = ap.parse_args()

    audit_work = os.path.abspath(args.out_dir)
    kgen_olean = os.path.join(audit_work, "kgen_olean")
    kglow_olean = os.path.join(audit_work, "olean")
    setup_root = os.path.join(audit_work, "setup")
    progress_md = os.path.join(audit_work, "REPLAY_PROGRESS.md")
    shutil.rmtree(audit_work, ignore_errors=True)
    os.makedirs(kgen_olean, exist_ok=True)
    os.makedirs(kglow_olean, exist_ok=True)
    os.makedirs(setup_root, exist_ok=True)

    print("=== Gate V1: Cold Sequential Build into /tmp/KGLOW_AUDIT ===")
    kgen_stats = compile_mod_list(
        list(KGEN_REUSED_21), kgen_olean, [kgen_olean], setup_root, progress_md, "Replay-KGen"
    )
    kglow_stats = compile_mod_list(
        KGLOW_MODULES, kglow_olean, [kglow_olean, kgen_olean], setup_root, progress_md, "Replay-KGLow"
    )
    all_stats = kgen_stats + kglow_stats
    max_pass = max(r["pass_mib"] for r in all_stats)
    max_mod = max(all_stats, key=lambda r: r["pass_mib"])["mod"]
    print(f"[PASS] V1 Cold Build: {len(all_stats)}/{len(KGEN_REUSED_21) + len(KGLOW_MODULES)} compiled, max pass={max_pass:.1f} MiB ({max_mod}).")

    cold_hashes: Dict[str, str] = {}
    cold_hashes.update(collect_olean_hashes(kgen_olean, "kgen_olean/"))
    cold_hashes.update(collect_olean_hashes(kglow_olean, "olean/"))

    if args.write_hashes:
        src_hash_path = os.path.join(ROOT, "HASHES.sha256")
        with open(src_hash_path, "w") as f:
            for p in sorted(glob.glob(os.path.join(SRC_ROOT, "**", "*.lean"), recursive=True)):
                rel = os.path.relpath(p, ROOT)
                f.write(f"{sha256_file(p)}  {rel}\n")
        olean_hash_path = os.path.join(ROOT, "OLEAN_HASHES_build.sha256")
        with open(olean_hash_path, "w") as f:
            for rel, h in sorted(cold_hashes.items()):
                f.write(f"{h}  {rel}\n")
        print(f"Wrote {src_hash_path} and {olean_hash_path}.")

    # Verify live == cold if /tmp/KGLOW/{olean,kgen_olean} exist
    if os.path.isdir("/tmp/KGLOW/olean") and os.path.isdir("/tmp/KGLOW/kgen_olean"):
        live_hashes: Dict[str, str] = {}
        live_hashes.update(collect_olean_hashes("/tmp/KGLOW/kgen_olean", "kgen_olean/"))
        live_hashes.update(collect_olean_hashes("/tmp/KGLOW/olean", "olean/"))
        if live_hashes != cold_hashes:
            diffs = [k for k in sorted(set(live_hashes) | set(cold_hashes)) if live_hashes.get(k) != cold_hashes.get(k)]
            raise RuntimeError(f".olean parity mismatch (live vs cold): {diffs}")
        print(f"[PASS] V1 Parity: {len(cold_hashes)}/{len(cold_hashes)} .olean hashes match live == cold bit-for-bit.")

    olean_manifest = os.path.join(ROOT, "OLEAN_HASHES_build.sha256")
    if os.path.exists(olean_manifest):
        rc, out, err = run_cmd(["sha256sum", "-c", olean_manifest], cwd=audit_work)
        if rc != 0:
            raise RuntimeError(f"OLEAN_HASHES_build.sha256 verification failed:\n{out}\n{err}")
        print(f"[PASS] V1 Manifest: OLEAN_HASHES_build.sha256 OK ({len(cold_hashes)} files).")

    src_manifest = os.path.join(ROOT, "HASHES.sha256")
    if os.path.exists(src_manifest):
        rc, out, err = run_cmd(["sha256sum", "-c", src_manifest], cwd=ROOT)
        if rc != 0:
            raise RuntimeError(f"HASHES.sha256 verification failed:\n{out}\n{err}")
        print("[PASS] V1 Src Manifest: HASHES.sha256 OK.")

    gate_v2_axioms(audit_work, kglow_olean, kgen_olean)
    loc_map = gate_v3_hygiene()
    gate_v4_port_diff()
    gate_v5_audit_types(audit_work, kglow_olean, kgen_olean)
    gate_v6_tamper_suite(audit_work, kglow_olean, kgen_olean)

    summary = {
        "modules": all_stats,
        "kgen_count": len(kgen_stats),
        "kglow_count": len(kglow_stats),
        "max_pass_mib": max_pass,
        "max_pass_mod": max_mod,
        "max_loc": max(loc_map.values()),
        "total_loc": sum(loc_map.values()),
        "status": "ALL_GATES_PASS",
    }
    with open(os.path.join(audit_work, "AUDIT_SUMMARY.json"), "w") as f:
        json.dump(summary, f, indent=2)
    print(f"=== ALL GATES V1-V6 PASSED ({len(all_stats)}/{len(all_stats)} modules, max RAM {max_pass:.1f} MiB ({max_mod}), max LOC {max(loc_map.values())}) ===")


if __name__ == "__main__":
    main()
