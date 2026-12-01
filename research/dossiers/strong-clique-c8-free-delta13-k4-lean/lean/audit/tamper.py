#!/usr/bin/env python3
"""Native tamper suite for K4D13 (coordinator, 2026-11-30). Uses the cold-replay oleans in REPLAY/olean.
Each tamper copies REPLAY/src, edits one line, recompiles the affected chain into its own olean dir
(gate-checked via memacct.py >= 0, runner-gated via compile_k4d13.py) and records rc."""
import os, re, shutil, subprocess, sys, time, json
REPLAY = sys.argv[1] if len(sys.argv) > 1 else "/tmp/k4d13_nv"
BASE = sys.argv[2] if len(sys.argv) > 2 else "/tmp/k4d13_tamper"
TOOL = "/workspace/research/STRC6/k4d13/tools/compile_k4d13.py"
def gate():
    while True:
        out = subprocess.run(["timeout","30","python3","/workspace/research/sched/memacct.py"],capture_output=True,text=True).stdout
        m = re.search(r"effective_free=(-?\d+)", out.strip().splitlines()[-1] if out.strip() else "")
        if m and int(m.group(1)) >= 0: return
        print("gate waiting", m.group(1) if m else None, flush=True); time.sleep(30)
def compile_mod(tid, mod, extra=(), no_olean=False, src_override=""):
    gate()
    d = f"{BASE}/{tid}"
    cmd = ["python3","-B",TOOL,"--phase",f"Tamper-{tid}","--need","600","--src-root",f"{d}/src",
           "--extra-src-root",f"{d}/src","--olean-root",f"{d}/olean","--extra-olean-dir",f"{d}/olean",
           "--extra-olean-dir",f"{REPLAY}/olean","--setup-root",f"{d}/setup","--progress-md",f"{d}/PROGRESS.md"]
    if no_olean: cmd.append("--no-olean")
    if src_override: cmd += ["--src-override", src_override]
    cmd.append(mod)
    r = subprocess.run(cmd, capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr
def edit(tid, rel, old, new, count=1):
    d = f"{BASE}/{tid}"
    if os.path.exists(d): shutil.rmtree(d)
    shutil.copytree(f"{REPLAY}/src", f"{d}/src")
    p = f"{d}/src/{rel}"; s = open(p).read()
    assert old in s, (tid, old)
    open(p,"w").write(s.replace(old, new, count))
T = [
 ("A_main_13to12","K4D13/Main.lean","{Δ : ℕ} (hΔ : 13 ≤ Δ)","{Δ : ℕ} (hΔ : 12 ≤ Δ)",["K4D13.Main"]),
 ("B_fin_13to12","K4D13/Main.lean","    (hΔ : 13 ≤ Δ)\n    (hmax : G.maxDegree ≤ Δ)\n    (hC8 : ¬ ∃ (u : Fin N)","    (hΔ : 12 ≤ Δ)\n    (hmax : G.maxDegree ≤ Δ)\n    (hC8 : ¬ ∃ (u : Fin N)",["K4D13.Main"]),
 ("C_bound_minus1","K4D13/Main.lean","    C.card ≤ 7 * (Δ - 3) := by","    C.card ≤ 7 * (Δ - 3) - 1 := by",["K4D13.Main"]),
 ("D_cycle8to9","K4D13/Main.lean","p.IsCycle ∧ p.length = 8)\n    (C : Finset (Sym2 V))\n    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)\n    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,\n      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),\n      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :\n    C.card ≤ 7 * (Δ - 3) := by","p.IsCycle ∧ p.length = 9)\n    (C : Finset (Sym2 V))\n    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)\n    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,\n      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),\n      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :\n    C.card ≤ 7 * (Δ - 3) := by",["K4D13.Main"]),
 ("E_maxdeg_plus1","K4D13/Main.lean","    (hmax : G.maxDegree ≤ Δ)\n    (hC8 : ¬ ∃ (u : V)","    (hmax : G.maxDegree ≤ Δ + 1)\n    (hC8 : ¬ ∃ (u : V)",["K4D13.Main"]),
 ("F_wall1_13to12","K4D13/Wall1_D13.lean","theorem wall1_T_ge_4_bound_slack {V : Type*} [Fintype V] [DecidableEq V]\n    (G : SimpleGraph V) [DecidableRel G.Adj]\n    {Δ : ℕ} (hΔ : 13 ≤ Δ)","theorem wall1_T_ge_4_bound_slack {V : Type*} [Fintype V] [DecidableEq V]\n    (G : SimpleGraph V) [DecidableRel G.Adj]\n    {Δ : ℕ} (hΔ : 12 ≤ Δ)",["K4D13.Wall1_D13"]),
 ("G_wall2_13to12","K4D13/Wall2_D13.lean","{Δ : ℕ} (hΔ : 13 ≤ Δ)","{Δ : ℕ} (hΔ : 12 ≤ Δ)",["K4D13.Wall2_D13"]),
 ("H_stair_2k_minus1","K4D13/Staircase_Realize_Low.lean","(hΔ : 2 * k ≤ Δ)","(hΔ : 2 * k - 1 ≤ Δ)",["K4D13.Staircase_Realize_Low"]),
 ("I_stab_14to13","K4D13/StabilityUnique_D13.lean","    {Δ : ℕ} (hΔ : 14 ≤ Δ)","    {Δ : ℕ} (hΔ : 13 ≤ Δ)",["K4D13.StabilityUnique_D13"]),
 ("J_t3_70to69","K4D13/T3_K47.lean","(hC70 : 70 ≤ C.card)","(hC70 : 69 ≤ C.card)",["K4D13.T3_K47"]),
 ("K_superadd_8","K4D13/Wall1_D13.lean","theorem h_D13_superadd {a b : ℕ} (hab : a + b ≤ 7)","theorem h_D13_superadd {a b : ℕ} (hab : a + b ≤ 8)",["K4D13.Wall1_D13"]),
 ("L_drop_hC8","K4D13/Main.lean","    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)\n","    (hC8 : True)\n",["K4D13.Main"]),
 ("M_drop_hmax","K4D13/Main.lean","    (hmax : G.maxDegree ≤ Δ)\n    (hC8 : ¬ ∃ (u : V)","    (hmax : True)\n    (hC8 : ¬ ∃ (u : V)",["K4D13.Main"]),
 ("N_drop_hCdist","K4D13/Main.lean","      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :\n    C.card ≤ 7 * (Δ - 3) := by","      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 3) :\n    C.card ≤ 7 * (Δ - 3) := by",["K4D13.Main"]),
]
res = {}
only = set(os.environ.get("ONLY","").split(",")) - {""}
for tid, rel, old, new, mods in T:
    if only and tid not in only: continue
    edit(tid, rel, old, new)
    rc = None
    for m in mods:
        rc, out = compile_mod(tid, m)
        open(f"{BASE}/{tid}/out_{m}.txt","w").write(out)
        if rc != 0: break
    res[tid] = {"rc": rc, "expect": "FAIL", "verdict": "REJECTED" if rc != 0 else "ACCEPTED(!)"}
    print(tid, res[tid], flush=True)
# sorry propagation
if not only or "S_sorry_hamconn" in only:
    tid = "S_sorry_hamconn"; d = f"{BASE}/{tid}"
    if os.path.exists(d): shutil.rmtree(d)
    shutil.copytree(f"{REPLAY}/src", f"{d}/src")
    p = f"{d}/src/K4D13/HamConn7.lean"; s = open(p).read()
    i = s.index("theorem dense7_ext_deg_le_one"); j = s.index(":= by", i)
    k = s.find("\nend", j)
    s = s[:j] + ":= by\n  sorry\n" + s[k:]
    open(p,"w").write(s)
    chain = ["K4D13.HamConn7","K4D13.T3_K47","K4D13.Dense7_Core","K4D13.Wall1_D13","K4D13.Main"]
    ok = True
    for m in chain:
        rc, out = compile_mod(tid, m); open(f"{d}/out_{m}.txt","w").write(out)
        if rc != 0: ok = False; break
    ax = ""
    if ok:
        os.makedirs(f"{d}/src/K4D13Audit", exist_ok=True)
        open(f"{d}/src/K4D13Audit/Ax.lean","w").write("module\n\npublic import K4D13.Main\n\n#print axioms K4D13.c8free_strongClique_le_d13\n")
        rc, ax = compile_mod(tid, "K4D13Audit.Ax", no_olean=True)
    res[tid] = {"chain_ok": ok, "sorryAx_in_headline": ("sorryAx" in ax), "axioms_out": ax[-600:]}
    print(tid, res[tid], flush=True)
json.dump(res, open(f"{BASE}/tamper_results.json","w"), indent=1)
