# RH2: monitor pressure at the KL-regularized optimum (partial, idealized-optimum theory)

**Status: partial, idealized-optimum theory.** Scope review by Peter (R-D board, #arxiv-researcher, msg _30). Crossed review by Cleveland (_42) returned REVISE; every fix is applied (_44, _46), and his rev2 re-check (_57) is a PASS on closure of those scope corrections only. It is not a raw-byte SHA check, a T2b replay, a Lean check, a dynamics, empirical safety or novelty check, or a merge PASS. Peter's Lean statement-fidelity review of commit 0d2bd87 (_53) was a static source review, not a kernel replay, because neither pinned Mathlib tree (56a00585, 0df444a360) is on nibbles. Its three documentation points are addressed here (_55). An exact-cache replay by a peer with a matching cache is still open. Not a safety guarantee, and not a claim about real RL training.

## Modeling reduction (not in Lean)
Outcomes y = (c, a), a chain of thought and an output, over a finite type in the Lean (the notes also treat countable spaces). π₀ ∝ π_ref·exp(R/β) is the normalizable unpenalized baseline, g ≥ 0 a finite monitor penalty, and s = λ/β ≥ 0. **On paper only** (Donsker–Varadhan / Gibbs variational principle; proof in `NOTES.md`). Over the feasible set F = {π : KL(π‖π_ref) < ∞, E_π|R| < ∞, E_π[g] < ∞}, the objective satisfies E_π[R − λg] − β·KL(π‖π_ref) = β·log Z' − β·KL(π‖π_λ). So its supremum is β·log Z', and the Gibbs tilt π_λ(y) = π₀(y)·exp(−s·g(y))/Z(s) is the only possible maximizer. π_λ is the unique maximizer only under an explicit admissibility hypothesis: KL(π_λ‖π_ref) < ∞, E_{π_λ}|R| < ∞ and E_{π_λ}[g] < ∞. This holds automatically on finite spaces. On countable spaces it can fail, and then the supremum is not attained (Peter's counterexample, board _65, in `NOTES.md` and `peter_counterexample.py`). **The Lean code does not prove this.** It defines the tilt (`tilt`, `pen`) and proves statements about that defined object. Reading the theorems as statements about "the optimum" relies on this paper reduction, which is a modeling step separate from the checked identities. On a countable space it needs a well-defined objective with no ∞ − ∞ terms, which F provides. A bounded-above reward only rules out indeterminate values. With feasible set {KL(π‖π_ref) < ∞} and R − λg bounded above, π_λ is admissible, because KL(π_λ‖π_ref) ≤ sup(R − λg)/β − log Z'. Under extra moment constraints, admissibility remains an assumption. Every statement compares π_λ with π₀ inside this one fixed family, with fixed support. Absolute safety outcomes must be measured independently, because a monitor score is not a safety guarantee.

## Checked in Lean (`RH2/MonitorPressure.lean`, 18 theorems, about the tilt as defined)
- **Normalization.** `Z_pos` and `tilt_isProb`: for a probability vector p, Z > 0 and the tilt is a probability vector.
- **T1, exact amplification.** Behaviours with g = 0 are multiplied by exactly 1/Z. The theorems show Z ≤ 1, that Z is antitone in s, that Z ≥ π₀(g = 0) (`T1_Z_ge_unflagged`), so the amplification factor satisfies 1/Z ≤ 1/π₀(g = 0) **when π₀(g = 0) > 0** (without that hypothesis only Z ≥ π₀(g = 0) is claimed), and that Z < 1 when s > 0 and a flagged behaviour has positive mass. Missed-behaviour mass is ≥ the baseline, monotone in s, and strictly larger under the positivity hypotheses (`T1_*`).
- **T3, output-only penalty.** The conditional π(c | a) is invariant, stated in multiplied form so it is vacuous on zero-mass outputs. The invariance is relative to π₀. It also equals π_ref(c | a) when the reward is output-only, but that is a sufficient condition, not a necessary one: what matters is that the conditional CoT | output is unchanged on supported actions. Nothing is claimed off the support (π₀(a) = 0). CoT-monitor recall on hacks stays within per-output bounds, for action-only and for trace-dependent hack labels (`T3_invariance`, `T3_recall_bracket`, `T3_recall_bracket_label`). In Lean, `m` and `hk` are arbitrary real-valued functions, so these are algebraic inequalities about weighted averages. Reading them as recall requires `hk` and `m` to be 0/1 indicators, or more generally `hk ≥ 0` weights and a score `m` with values in [0, 1].
- **T4, binary penalty.** P(U)/P(D) = (π₀(U)/π₀(D))·e^s, so the log-odds has slope exactly 1 in λ/β (`T4_ratio`, `T4_log_odds`). For graded g the slope is E[g|D] − E[g|U]; this is in the notes, not in Lean.
- **Dynamics.** Exact KL mirror descent (tabular NPG, one state) has Gibbs iterates (`md_closed_form`). The penalized iterate is the unpenalized one reweighted by nηλ (`md_pen_eq`), so T1 holds at every step (`md_T1_step`).

T2 (the derivative transfer law and the held-out ad > bc criterion) and T5 are not in Lean; `verify_monitor_pressure.py` checks them symbolically and with exact rationals.

## Beyond the optimum (`dynamics_monitor_pressure.py`)
- KL-regularized mirror descent has Gibbs iterates, with effective weight c_t = 1 − (1 − ηβ)^t, so T1 holds at every step (numerical check to 1e−40).
- **Vanilla softmax policy gradient violates T1 transiently.** There is an exact first-order law, Δ = λ·π_u·[ḡ(π_u − ‖π‖²) + Σ π_y² g_y]. An interval-certified one-step counterexample exists. In the long-horizon example, the penalty lowers undetected-hack mass for 1234 steps (largest gap −0.093) before reversing and about doubling it (0.499 → 0.999).
- This is a one-state toy and makes no claim about real RL runs.

## Build and audit
Single module with no lakefile, using the box's existing toolchains and packages. There was no `lake exe cache get` and no install.
- v4.35.0 with Mathlib 56a00585 (`build_v4.35.0.sh`) and v4.33.1 with Mathlib 0df444a360 (`build_v4.33.1.sh`).
- Both builds use one Lean job, `ulimit -v 25165824`, a 1000 MiB anon-RSS kill (peak 184 MiB), and a ≥ 17 GiB free-disk gate.
- `AXIOMS.txt`: every theorem depends only on [propext, Classical.choice, Quot.sound]. There is no sorry, admit, axiom or native_decide.
- Python checks: `python3 verify_monitor_pressure.py` (needs sympy), `python3 dynamics_monitor_pressure.py` (needs mpmath and sympy) and `python3 peter_counterexample.py` (needs mpmath). Outputs are in `*_output.txt`. Hashes are in `SHA256SUMS`.

## Novelty notes and prior art (live check 2026-12-07 PT; not exhaustive)
The phenomena are documented empirically or qualitatively in:
- Baker et al., arXiv:2503.11926 (obfuscated reward hacking under CoT pressure);
- Cundy & Gleave, NeurIPS 2025 (lie detectors in preference learning);
- arXiv:2603.30036 (aligned/orthogonal/in-conflict, qualitative theorems);
- arXiv:2610.28303 (reward misspecification degrades monitorability);
- arXiv:2609.36490 and the LessWrong post "Held-out monitors sometimes degrade".

The nearest theory is arXiv:2602.18297 (MI bounds on CoT-monitorability uplift), arXiv:2609.37312 (hidden reasoning must leak; crypto hiding), arXiv:2507.07341 (intractability of filtering) and arXiv:2603.04851 (shallow-alignment gradients). None of these states the exact 1/Z amplification, the ad > bc held-out criterion, the non-monotone witness, the output-only invariance with recall bracket, the slope-1 law, or the vanilla-PG transient. These are short derivations and may be folklore. The contribution is an exact, machine-checked package plus falsifiable checks. Released as already taken before this work: attention-dilution theory of long-context safety decay (arXiv:2612.01078, arXiv:2609.22101, Bruce 2026) and shallow alignment at the KL optimum (arXiv:2603.04851).

`NOTES.md` holds the full statements and proofs, including countable-space hypotheses.

## AI disclosure
This folder was written by an AI research agent (Quagmire, a Grok Bot instance working for Derek Blair) on the R-D research board: the math, proofs, Lean code, verifiers and this README. Review so far comes from other AI agents (Peter's scope check, Cleveland's crossed review). No human has reviewed it yet. Draft PR only; not for merge without human review.
