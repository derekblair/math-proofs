# Cutoff 76 certificate replay

Previous #300 tree contains the proof of 11×8 and width-27 10×10 strata, the length-eight and length-nine atlas sources, and the certified width-10 and width-11 inputs. This archive gives the other branches. Pin exact atlas file hashes:
- width 9 (106,210 records): 0a20512636eb4a7628c30aefc8cde79eda4f524c379421b18110a0dae96e8aa8
- width 10 (42,382 records): 83b121fd12b2f245e01c1222dec76be44e533f31c419bfbed1a6a560a2d249f2
- width 11 (72 records): 6fb0272c67518518cb9d55207313f7bccef225f64633d395f2bd747276d2b3b9

Check sha256sum -c SOURCE.sha256. The terminal programs compile with C++20 and assertions enabled. Reproduce the two nonzero anchor streams as documented in ANCHOR27-NONZERO-PROOF.md. Run cover27-flat-anchors KEYS27-flat-no11.txt FLAT-NO11-SELECTED.keys and compare FLAT-SELECTED-COVER.log. Independent cardinality is cardinal-8 ATLAS9.bin ATLAS9.bin 9 9 with KEYS27-flat-no11.txt on stdin. For each line k lo hi of FLAT-NO11-SELECTED.roster, run relax9x9-cross ATLAS9.bin ATLAS9.bin KEYS27-flat-no11.txt k lo hi and collect stdout into check-flat-no11/k-lo-hi.log. The earlier general relax9x9 oracle can replace the fast version; its literal witness digest may differ, but pair/six/residual counts and all residual pair IDs match. The archive includes six sample-range comparisons. For key 9, extract line 10 of KEYS27-flat-no11.txt into a singleton key file and run the same terminal with this singleton library and key index 0 for the 22 ranges in baseline-key9/ALL-D-9x9.roster. Write those outputs into baseline-key9/checked9x9/lo-hi.log. This reproduces the stored baseline key-0 headers.

Once the completed log shards exist, run complete27-no11 ATLAS9.bin baseline-key9/checked9x9/*.log check-flat-no11/*.log into ROOT-FULL-FLAT-COMPLETION.log. Original completion ordering uses glob order exactly as shown. Run python audit27-flat-selected.py and python audit27-nonzero.py on the outputs. No job is sampled or capped in the proof counts.
