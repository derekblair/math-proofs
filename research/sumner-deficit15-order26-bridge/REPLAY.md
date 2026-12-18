# Repository replay

Run `python3 check.py` here to reconstruct and replay the exact archive. Pass `--fresh-caps`, `--fresh` or `--fresh-all` to select the modes described in [README](README.md). The wrapper verifies the exact archive and proof-text hashes before running. The default mode checks the precise full adaptive roster and compares the certificates afresh; the optional modes additionally rebuild native atlases.
