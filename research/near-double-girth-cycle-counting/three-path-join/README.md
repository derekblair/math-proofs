# Signed three-path counting for long cycles

Status: written proof and exact external controls. No end-to-end Lean
certificate, runtime benchmark, or claim of literature priority.

This companion to the near-double-girth result removes vertex transitivity
and instead assumes a bounded ratio of target length to a supplied
girth lower bound. It uses the actual unknown endpoints as join keys.
The speed comparison is against an explicit two-half method on the same
ordinary adjacency-list model, not against all exact counting algorithms.

* [Proof and model-matched comparisons](PROOF.md)
* [Exact expected replay output](CONTROL.log)
* Run `python3 replay.py | diff - CONTROL.log` using standard-library Python.
  The finite controls run a scalar join and an independent DFS; they do not
  exercise the fast matrix routine or large asymptotic inputs.
