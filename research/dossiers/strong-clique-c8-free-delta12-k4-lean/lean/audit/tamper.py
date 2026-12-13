#!/usr/bin/env python3
"""Native tamper suite for K4D12 (native, Neon review pending). Uses the cold-replay oleans in REPLAY/olean
(plus the 72 read-only upstream oleans of PR #237). Each tamper copies REPLAY/src, edits one statement, recompiles
the edited module and everything downstream of it (replay order) into its own olean dir (memacct.py gate >= 0,
runner-gated via compile_k4d12.py) and records rc. Expect every tamper REJECTED. Sorry-propagation tests check
that a sorry inside Star5 / Lemma 7A reaches #print axioms of the main theorem as sorryAx."""
import os, re, shutil, subprocess, sys, time
REPLAY = sys.argv[1] if len(sys.argv) > 1 else "/tmp/k4d12_replay"
BASE = sys.argv[2] if len(sys.argv) > 2 else "/tmp/k4d12_tamper"
R = "/workspace/research/STRC6"
TOOL = f"{R}/k4d12/tools/compile_k4d12.py"
ORDER = open(f"{R}/k4d12/replay_modules.txt").read().split()
def deps(src):
    return {m: set("K4D12." + x for x in re.findall(r"^public import K4D12\.(\w+)", open(f"{src}/{m.replace('.', '/')}.lean").read(), re.M)) for m in ORDER}
def downstream(mod, src):
    D = deps(src); S = {mod}
    for m in ORDER:
        if D[m] & S: S.add(m)
    return [m for m in ORDER if m in S]
def gate():
    while True:
        out = subprocess.run(["timeout","30","python3",f"/workspace/research/sched/memacct.py"],capture_output=True,text=True).stdout
        m = re.search(r"effective_free=(-?\d+)", out.strip().splitlines()[-1] if out.strip() else "")
        if m and int(m.group(1)) >= 0: return
        print("gate waiting", m.group(1) if m else None, flush=True); time.sleep(30)
def compile_mod(tid, mod, no_olean=False, src_override=""):
    gate(); d = f"{BASE}/{tid}"
    cmd = ["python3","-B",TOOL,"--phase",f"Tamper-{tid}","--need","600","--src-root",f"{d}/src",
           "--extra-src-root",f"{d}/src","--extra-src-root",f"{R}/k4d13/src","--extra-src-root",f"{R}/kglow/src",
           "--extra-src-root",f"{R}/kgen/src","--olean-root",f"{d}/olean","--extra-olean-dir",f"{d}/olean",
           "--extra-olean-dir",f"{REPLAY}/olean","--extra-olean-dir","/tmp/K4D13/olean",
           "--extra-olean-dir","/tmp/K4D13/kglow_olean","--extra-olean-dir","/tmp/K4D13/kgen_olean",
           "--setup-root",f"{d}/setup","--progress-md",f"{d}/PROGRESS.md"]
    if no_olean: cmd.append("--no-olean")
    if src_override: cmd += ["--src-override", src_override]
    cmd.append(mod)
    r = subprocess.run(cmd, capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr
def fresh(tid):
    d = f"{BASE}/{tid}"
    if os.path.exists(d): shutil.rmtree(d)
    shutil.copytree(f"{REPLAY}/src", f"{d}/src"); return d
def edit(tid, rel, old, new):
    d = fresh(tid); p = f"{d}/src/{rel}"; s = open(p).read()
    assert old in s, (tid, old); open(p,"w").write(s.replace(old, new, 1))
MAIN_SIG_TAIL = "p.IsCycle ∧ p.length = 8)\n    (C : Finset (Sym2 V))"
T = [
 ("A_main_12to11","K4D12/Main.lean","{Δ : ℕ} (hΔ : 12 ≤ Δ)","{Δ : ℕ} (hΔ : 11 ≤ Δ)"),
 ("B_fin_12to11","K4D12/Main.lean","    (hΔ : 12 ≤ Δ)\n    (hmax : G.maxDegree ≤ Δ)\n    (hC8 : ¬ ∃ (u : Fin N)","    (hΔ : 11 ≤ Δ)\n    (hmax : G.maxDegree ≤ Δ)\n    (hC8 : ¬ ∃ (u : Fin N)"),
 ("C_bound_minus1","K4D12/Main.lean","    C.card ≤ 7 * (Δ - 3) := by","    C.card ≤ 7 * (Δ - 3) - 1 := by"),
 ("D_cycle8to9","K4D12/Main.lean",MAIN_SIG_TAIL,MAIN_SIG_TAIL.replace("= 8)","= 9)")),
 ("E_maxdeg_plus1","K4D12/Main.lean","    (hmax : G.maxDegree ≤ Δ)\n    (hC8 : ¬ ∃ (u : V)","    (hmax : G.maxDegree ≤ Δ + 1)\n    (hC8 : ¬ ∃ (u : V)"),
 ("F_hD12_27to26","K4D12/Wall1_D12.lean","  | 4 => 27","  | 4 => 26"),
 ("G_ex9_27to26","K4D12/Ex9_27.lean","    K.edgeFinset.card ≤ 27 := by","    K.edgeFinset.card ≤ 26 := by"),
 ("H_cell43_40to39","K4D12/Cell43.lean","(C.filter fun e => ∀ v ∈ e, v ∉ U).card + 40 := by","(C.filter fun e => ∀ v ∈ e, v ∉ U).card + 39 := by"),
 ("I_star5_4to3","K4D12/Star5.lean","(hE : 4 ≤ (FG G u).edgeFinset.card) :\n    (∃ (L","(hE : 3 ≤ (FG G u).edgeFinset.card) :\n    (∃ (L"),
 ("J_w2a_64to63","K4D12/W2Special.lean","(hC_low : 64 ≤ C.card)","(hC_low : 63 ≤ C.card)"),
 ("K_l7a_16to15","K4D12/L7Gen.lean","(hn : Fintype.card W = 7) (hE : 16 ≤ J.edgeFinset.card) {a b : W} (hab : a ≠ b)\n    (ha :","(hn : Fintype.card W = 7) (hE : 15 ≤ J.edgeFinset.card) {a b : W} (hab : a ≠ b)\n    (ha :"),
 ("L_drop_hC8","K4D12/Main.lean","    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)\n","    (hC8 : True)\n"),
 ("M_drop_hmax","K4D12/Main.lean","    (hmax : G.maxDegree ≤ Δ)\n    (hC8 : ¬ ∃ (u : V)","    (hmax : True)\n    (hC8 : ¬ ∃ (u : V)"),
 ("N_edist_3","K4D12/Main.lean","      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :\n    C.card ≤ 7 * (Δ - 3) := by","      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 3) :\n    C.card ≤ 7 * (Δ - 3) := by"),
]
only = set(os.environ.get("ONLY","").split(",")) - {""}
for tid, rel, old, new in T:
    if only and tid not in only: continue
    edit(tid, rel, old, new); d = f"{BASE}/{tid}"
    mod = "K4D12." + rel.split("/")[1][:-5]; rc = 0; failed = None
    for m in downstream(mod, f"{d}/src"):
        rc, out = compile_mod(tid, m); open(f"{d}/out_{m}.txt","w").write(out)
        if rc != 0: failed = m; break
    print(tid, {"rc": rc, "failed_at": failed, "verdict": "REJECTED" if rc != 0 else "ACCEPTED(!)"}, flush=True)
SORRY = [("S_sorry_star5","K4D12/Star5.lean","theorem star5"),("S_sorry_l7aP6","K4D12/L7Gen.lean","theorem lemma7A_P6")]
for tid, rel, anchor in SORRY:
    if only and tid not in only: continue
    d = fresh(tid); p = f"{d}/src/{rel}"; s = open(p).read()
    i = s.index(anchor); j = s.index(":= by", i)
    k = min(x for x in (s.find("\ntheorem", j), s.find("\nlemma", j), s.find("\nprivate", j), s.find("\n/--", j), s.find("\nend", j)) if x != -1)
    s = s[:j] + ":= by\n  sorry\n" + s[k:]; open(p,"w").write(s)
    mod = "K4D12." + rel.split("/")[1][:-5]; ok = True
    for m in downstream(mod, f"{d}/src"):
        rc, out = compile_mod(tid, m); open(f"{d}/out_{m}.txt","w").write(out)
        if rc != 0: ok = False; break
    ax = ""
    if ok:
        os.makedirs(f"{d}/src/K4D12Audit", exist_ok=True)
        open(f"{d}/src/K4D12Audit/Ax.lean","w").write("module\n\npublic import K4D12.Main\n\n#print axioms K4D12.c8free_strongClique_le_d12\n")
        rc, ax = compile_mod(tid, "K4D12Audit.Ax", no_olean=True); open(f"{d}/out_ax.txt","w").write(ax)
    print(tid, {"chain_ok": ok, "sorryAx_in_main": "sorryAx" in ax, "verdict": "PROPAGATED" if "sorryAx" in ax else "CHECK"}, flush=True)
print("TAMPER_DONE")
