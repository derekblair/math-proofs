# Further skew-safe re-split

The antichain argument for a stored pending stack applies to any verified residual
frontier just as it applies to the original frontier.  This additional script
checks the first tier's exact association with the original frontier while holding
all parent-tier worker locks, then retains first-tier cursor digests and expands
a new physical frontier from its remaining pending rows. The original and the
first tier are both frozen before the second tier runs. The final joined tally is
the first paired audit tally (including both prior tiers) plus the newest
contiguous cursor totals; earlier counters are never added again.

```sh
python3 tail_chain.py init live24tail live24tail2 --upstream live24
python3 driver.py live24tail2 --bin ./shard-fixedc8 --workers 7 --seconds 120 --budget 25000000
python3 tail_chain.py audit live24tail live24tail2 --upstream live24 --strict
```

First validate a positive leaf-count control using the first re-split replay of
order 19. Clone its middle (tail) tier, keep 27 lower roots closed and reset
root zero to its original 10-node prefixes using the unchanged worker. It has
two pending states. Re-split behind that cursor; strict joined audit agrees
exactly with the ordinary run: 237,751,315 nodes and 20 normalized leaves.
