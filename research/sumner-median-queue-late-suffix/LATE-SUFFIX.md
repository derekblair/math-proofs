# Late singleton suffix descent

This fourth Std-only module extends the frozen median queue modules. For a list of remote jobs of total size M, with signed tail key at most 2d at every site, every remote prefix has demand at most 2(p+M+d)−1, where p is consumed mass before the remote queue. With d>0 zero-offset singleton jobs appended, the final singleton attains that demand. Thus the entire queue fits exactly when the width is at least that demand. When p≥0 this also equals the ordinary peak using a zero sentinel. The lemma accepts the intended positive job sizes and offsets in [1,2d] with size=seats but needs neither positive remote sizes nor a lower offset bound. If seats differ from size the upper bound must hold on the full tail key 2(seats−size)+offset; the offset alone is not sufficient.

The literal replicate split `late_append` identifies the final s zero-offset singleton jobs. `late_suffix_descent` proves removal from d+s remaining jobs to d reduces the peak by exactly 2s with all remote deadlines still met. At p=0, d=12 (tail≤24) and d=13 (tail≤26), `late12` and `late13` give the reduced widths 2M+23 and 2M+25, respectively, and the larger peaks add 2s. No tournament geometry or census is asserted.

New source SHA-256: 80590ae522dca5891fef29b642daed26515edf9bbf817785aecdd51b445d5052. Pinned base module hashes in import order: 131aa65598c98fe3efe4248d003926ad655405c7502cf1a3d209b730a1207655 (MedianQueue), d756ea40e245dcddfde5218c6a4e2c2ee2b52122bf10288cc68046eb6481c77c (MedianQueueReplacement), f23407c4e4c57958ea0cb4d37baef0ab7fd6800d10aa42d4690b438563c43062 (MedianQueueSigned).

Verified on Nibbles Lean 4.34.1 Std, no native decision or sorry. The stdin replay command from a directory holding exact sources is:

```sh
set -eo pipefail
{ cat MedianQueue.lean; printf '\n'; for f in MedianQueueReplacement MedianQueueSigned MedianQueueLateSuffix; do sed '1d' "$f.lean"; printf '\n'; done; } | lean -j1 --stdin
```
