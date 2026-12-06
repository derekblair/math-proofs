# Compact source-first replay

Unlike the full pilot artifact, this variant omits all raw output logs and
the raw manifest. Use `./replay-compact.sh` to regenerate all four audited
chart-result logs, independently check 32 full-action grid controls, and
verify the frozen master, manifest, per-shard status bytes, and summary
against `PILOT-SHA256SUMS`. Use `sha256sum -c SOURCE-SHA256SUMS` for
archive integrity. No raw status logs are necessary for production;
see the receipt workflow in README.md.
