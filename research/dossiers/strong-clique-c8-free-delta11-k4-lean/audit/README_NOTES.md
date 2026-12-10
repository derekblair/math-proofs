# Notes to carry into the K4D11 PR README (native, Neon review pending)

**Module memory cap.** Every kept module was built under the 1000 MiB VmHWM cap. One failed attempt went over it:
the first layout of `K4D11.W70P3_00` (280 leaves) peaked at 1287.2 MiB VmHWM (2026-11-30 20:34 PST; anon 677 MB +
file-backed 609 MB). The memory guard did **not** stop it: the guard kills on anon+shmem > need+150 = 750 MB, and this
run stayed at 676 MB, so it finished rc=0. Its olean was discarded; the W70 trees were re-split to ≤ 100 leaves per
module (≤ 50 per theorem), and the rebuilt W70P3_00 peaked at 872.2 MiB. Two other over-cap test runs (W70P2_00 with a
raw omega, 1359.6 MiB; a scratch file, 1361.6 MiB) were stopped by the guard (rc 137). The cap is therefore enforced by
the per-module VmHWM check in BUILD_PROGRESS.md, not by the guard alone.
