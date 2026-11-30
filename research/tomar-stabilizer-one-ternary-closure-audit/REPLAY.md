# Cold replay

Regenerate canonical inventory with node master.js > MASTER.log. Its
SHA256 is 346d583326f04a29eaaf7c4c50aa10cd19689e25180dc1abe149819af230677f.
Then execute ./benchmark.sh. The exact manifest and whole status stream
are checked against the original archived immutable production receipts
and both modes must also agree byte-for-byte. Raw streams are generated
only on replay, not archived. Timing can vary by host and load, although
the exact output digests cannot. Check the local Lean file with Lean
4.27.0. This is an audit of two fixed charts-per-range benchmark suites;
closure was not used by the size-two production workload.
