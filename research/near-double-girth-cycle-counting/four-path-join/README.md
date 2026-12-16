# Signed four-path counting

Read PROOF.md for the graph reduction, weighted backend and asymptotics.
Reproduce finite controls using standard-library Python:

    python3 replay.py | diff - CONTROL.log
    python3 rect_replay.py | diff - RECT.log

These are semantic checks on small fixtures, not a fast matrix
runtime benchmark, exhaustive graph census, or Lean proof.
