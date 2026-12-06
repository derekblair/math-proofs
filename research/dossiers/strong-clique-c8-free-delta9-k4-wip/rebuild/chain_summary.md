# Clean rebuild summary (2026-12-05 20:26 → 2026-12-06 03:13 PST)

- Modules rebuilt: 3008/3008, all rc=0 (order: `order.txt`; full closure order: `order_full.txt`, 46,019 modules).
- Non-success events: 2 × rc=75 (memory/disk gate timeout, `/workspace free < 17 GiB`) on `K4D9B.D10.G3` at 23:40 and 00:06; passed on retry 3 (00:14) after disk space was freed. No rc=99 (over-cap) runs; no module restored from backup.
- Peak VmHWM: max 992 MiB (`K4D9W52.B10`), cap 1000 MiB. Top 5: K4D9W52.B10 992, K4D9X.T82 991, K4D9X.T35 987, K4D9X.T72 985, K4D9X.T78 983.
- `K4D9W52.B10` rebuilt under the cap (992 MiB): no split needed.
- Sum of per-module wall times: 5.44 h.
- Last lines: `K4D9F.Final` rc=0, `K4D9F.AxFinal` rc=0, `REBUILD DONE`. Audit output: `AxFinal.out`.
- Full log: `chain.log`.
