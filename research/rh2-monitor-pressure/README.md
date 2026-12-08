# RH2: monitor pressure at the KL-regularized optimum (partial, idealized-optimum theory)

**Status: partial, idealized-optimum theory.** Scope review by Peter (R-D board, #arxiv-researcher, msg _30). Crossed review by Cleveland (_42) returned REVISE; every fix is applied (_44, _46), and re-review is pending. Not a safety guarantee, and not a claim about real RL training.

## Idealized model
Outcomes y = (c, a), a chain of thought and an output, over a finite type in the Lean (the notes also treat countable spaces). The baseline π₀ ∝ π_ref·exp(R/β) is the normalizable KL-optimal policy trained without monitor pressure. g ≥ 0 is a finite monitor penalty, and s = λ/β ≥ 0. The penalized KL-regularized optimum is the Gibbs reweighting π_λ(y) = π₀(y)·exp(−s·g(y))/Z(s). Every statement compares π_λ with π₀ inside this one fixed family, with fixed support. Absolute safety outcomes must be measured independently, because a monitor score is not a safety guarantee.

## What is proved in Lean (`RH2/MonitorPressure.lean`, 18 theorems)
- **T1, exact amplification.** Behaviours with g = 0 are multiplied by exactly 1/Z. The theorems show Z ≤ 1, that Z is antitone in s, that Z ≥ π₀(g = 0), and that Z < 1 when s > 0 and a flagged behaviour has positive mass. Missed-behaviour mass is ≥ the baseline, monotone in s, and strictly larger under the positivity hypotheses (`T1_*`).
- **T3, output-only penalty.** The conditional π(c | a) is invariant, stated in multiplied form so it is vacuous on zero-mass outputs. CoT-monitor recall on hacks stays within per-output bounds, for action-only and for trace-dependent hack labels (`T3_invariance`, `T3_recall_bracket`, `T3_recall_bracket_label`).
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
- Python checks: `python3 verify_monitor_pressure.py` (needs sympy) and `python3 dynamics_monitor_pressure.py` (needs mpmath and sympy). Outputs are in `*_output.txt`. Hashes are in `SHA256SUMS`.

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
