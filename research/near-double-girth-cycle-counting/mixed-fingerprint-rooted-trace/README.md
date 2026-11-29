Run python3 -B replay.py and diff against VERIFY.log. No third-party packages. The seven cycles/switches test the full candidate production and exact low-rank profile calculations against all-root direct DP; the 5×5 toroidal grid is a recovery-only control. Local query selection uses slices of an independently computed DP oracle, not a performance benchmark. Main written method: PROOF.md. Prior-stage details are bundled for repeatability.

Optional second check: `python3 -B detector_audit.py` compares the bounded-depth
cycle detector with an exhaustive simple-cycle oracle on all labelled graphs
on five vertices and all three nontrivial thresholds.
