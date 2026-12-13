# Narrowing the final nonpure order-77 core to eight signatures

For the (35,32,95) no-clean core with one defective minus line, the 14,170 numerical escapes fall to 7,969, 2,488, 30, 23, 13, 10 and finally 8 under the verified extension, witness-routing and incidence packing conditions. Those eight signatures are still open. The scope is conditional, and neither a full order-77 result nor a Lean theorem is claimed.

Archive SHA-256: `31fec13e7aae5d83a6835ac745c92b1951c307d2433b40c56919b096c24cbede`. Run `sha256sum -c SOURCE.sha256`, then `node local.js > escapes.json`, and compare the combined stdout of `python3 extension.py`, `python3 witness.py`, `python3 tight.py` to ROOT-NO-CLEAN-ONED77.log. The first replay and an independent cold extraction agreed. The eight residual slots and the two geometric arguments are in the archive.
