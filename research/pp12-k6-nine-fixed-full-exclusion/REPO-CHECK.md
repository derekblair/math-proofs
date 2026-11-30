# Checking the ten published predecessor receipts

The ten copies in PREDECESSORS match the corresponding INDEPENDENT.log
files in research PR #221 at commit 502cbadce8b876f9848af3653b7ddf04a786e390.

Run this from the packet directory in the actual repository:

```sh
sha256sum -c REPO-PINS.sha256
sh replay.sh
```

The first check binds the bundled roster receipts to the corresponding
published sibling files. Replay each sibling packet to reproduce its
geometric roster and rooted exclusions independently.
