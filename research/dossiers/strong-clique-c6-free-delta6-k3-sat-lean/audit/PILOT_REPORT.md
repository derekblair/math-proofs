# Gate 0B Pilot Report (`STRC6/d6sat/PILOT_REPORT.md`)

- **Date:** 2026-11-30 01:52:04 PST
- **Runner:** `/workspace/research/STRC6/d6sat/run_low_d6.sh` (log `/tmp/D6SAT/run_low_d6.log`)
- **pilot_gen.py (`$RUN 250`):** `rc=0`, `wall=5.4207s`, `rss=43.27MB`
- **Disk under `/tmp/D6PILOT/`:** `.cnf` sum = `5.54 MiB`, `.lrat.xz` sum = `7.86 MiB`
- **Verdict:** **GO (all 5 SAT controls verify_witness=OK, all 13 UNSAT cake_rc=0 s VERIFIED UNSAT, all cake_rss <= 700 MB and raw LRAT <= 12 MiB)**

## Part A — 5 SAT Non-Vacuity Controls

| # | Job ID | rc | Wall | Peak RSS (`wait4`) | `tinycap` / `run_low_d6.log` | `verify_witness` | Stats |
|---:|---|---:|---:|---:|---|---|---|
| 1 | `J01_CTRL_S11_k3` | 10 | 0.18s | 26.78 MB | none (clean) | `True` | |E|=15, |C|=15, prof=[3, 1, 1] |
| 2 | `J02_CTRL_S11_k1` | 10 | 0.18s | 27.90 MB | none (clean) | `True` | |E|=19, |C|=15, prof=[1, 4, 1] |
| 3 | `J03_CTRL_S11_k2` | 10 | 0.17s | 27.90 MB | none (clean) | `True` | |E|=19, |C|=17, prof=[2, 2, 2] |
| 4 | `J04_P1_CTRL_k0` | 10 | 0.17s | 31.40 MB | none (clean) | `True` | |E|=21, |C|=20, prof=[0, 5, 0] |
| 5 | `J05_CTRL_unspl` | 10 | 0.18s | 33.03 MB | none (clean) | `True` | |E|=22, |C|=20, prof=[1, 4, 0] |

## Part B — 13 UNSAT LRAT + `cake_lpr_safe` Pilot Jobs

| # | Job ID | Raw/Core Cuts | `cadical` rc / wall / RSS | `cake_lpr` rc / wall / RSS | Raw LRAT | `.lrat.xz` | `tinycap` / `run_low_d6.log` |
|---:|---|---:|---|---|---:|---:|---|
| 6 | `J06_P0_r12` | 0/0 | `rc=20` / 0.18s / 33.03 MB | `rc=0` / 0.17s / 63.02 MB | 0.237 MiB | 0.061 MiB | none (clean) |
| 7 | `J07_P10` | 0/0 | `rc=20` / 0.28s / 33.28 MB | `rc=0` / 0.13s / 93.00 MB | 0.988 MiB | 0.459 MiB | none (clean) |
| 8 | `J08_P2` | 700/440 | `rc=20` / 0.31s / 33.83 MB | `rc=0` / 0.14s / 99.99 MB | 1.302 MiB | 0.592 MiB | none (clean) |
| 9 | `J09_P4` | 600/393 | `rc=20` / 0.27s / 33.98 MB | `rc=0` / 0.19s / 110.95 MB | 1.244 MiB | 0.525 MiB | none (clean) |
| 10 | `J10_P9_corr` | 0/0 | `rc=20` / 0.09s / 34.37 MB | `rc=0` / 0.14s / 111.95 MB | 0.399 MiB | 0.126 MiB | none (clean) |
| 11 | `J11_P3b_maxcut` | 976/677 | `rc=20` / 0.32s / 34.37 MB | `rc=0` / 0.16s / 129.99 MB | 1.774 MiB | 0.802 MiB | none (clean) |
| 12 | `J12_P9b_maxcl` | 0/0 | `rc=20` / 0.07s / 34.95 MB | `rc=0` / 0.16s / 148.84 MB | 0.458 MiB | 0.091 MiB | none (clean) |
| 13 | `J13_P3` | 1000/714 | `rc=20` / 0.33s / 34.95 MB | `rc=0` / 0.21s / 123.98 MB | 1.634 MiB | 0.731 MiB | none (clean) |
| 14 | `J14_P5` | 0/0 | `rc=20` / 0.44s / 34.99 MB | `rc=0` / 0.22s / 171.90 MB | 2.292 MiB | 0.927 MiB | none (clean) |
| 15 | `J15_P7` | 500/291 | `rc=20` / 0.35s / 35.13 MB | `rc=0` / 0.16s / 127.96 MB | 1.454 MiB | 0.608 MiB | none (clean) |
| 16 | `J16_P6` | 500/343 | `rc=20` / 0.47s / 35.42 MB | `rc=0` / 0.27s / 161.99 MB | 2.156 MiB | 0.964 MiB | none (clean) |
| 17 | `J17_P6b_peak` | 400/281 | `rc=20` / 0.42s / 35.78 MB | `rc=0` / 0.26s / 151.98 MB | 2.085 MiB | 0.934 MiB | none (clean) |
| 18 | `J18_P8` | 0/0 | `rc=20` / 0.50s / 35.90 MB | `rc=0` / 0.29s / 195.98 MB | 2.527 MiB | 1.044 MiB | none (clean) |

## Verbatim `run_low_d6.log` Excerpt (Gate 0B)

```text
2026-11-30 01:51:46 PST START need=250: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J01_CTRL_S11_k3.cnf
2026-11-30 01:51:46 PST END rc=10: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J01_CTRL_S11_k3.cnf
2026-11-30 01:51:46 PST START need=250: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J02_CTRL_S11_k1.cnf
2026-11-30 01:51:46 PST END rc=10: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J02_CTRL_S11_k1.cnf
2026-11-30 01:51:47 PST START need=250: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J02_CTRL_S11_k1.cnf
2026-11-30 01:51:47 PST END rc=10: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J02_CTRL_S11_k1.cnf
2026-11-30 01:51:47 PST START need=250: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J03_CTRL_S11_k2.cnf
2026-11-30 01:51:47 PST END rc=10: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J03_CTRL_S11_k2.cnf
2026-11-30 01:51:47 PST START need=250: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J04_P1_CTRL_k0.cnf
2026-11-30 01:51:47 PST END rc=10: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J04_P1_CTRL_k0.cnf
2026-11-30 01:51:47 PST START need=250: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J04_P1_CTRL_k0.cnf
2026-11-30 01:51:47 PST END rc=10: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J04_P1_CTRL_k0.cnf
2026-11-30 01:51:47 PST START need=250: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J04_P1_CTRL_k0.cnf
2026-11-30 01:51:47 PST END rc=10: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J04_P1_CTRL_k0.cnf
2026-11-30 01:51:47 PST START need=250: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J04_P1_CTRL_k0.cnf
2026-11-30 01:51:48 PST END rc=10: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J04_P1_CTRL_k0.cnf
2026-11-30 01:51:48 PST START need=250: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J04_P1_CTRL_k0.cnf
2026-11-30 01:51:48 PST END rc=10: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J04_P1_CTRL_k0.cnf
2026-11-30 01:51:48 PST START need=250: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J04_P1_CTRL_k0.cnf
2026-11-30 01:51:48 PST END rc=10: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J04_P1_CTRL_k0.cnf
2026-11-30 01:51:48 PST START need=250: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J04_P1_CTRL_k0.cnf
2026-11-30 01:51:48 PST END rc=10: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J04_P1_CTRL_k0.cnf
2026-11-30 01:51:48 PST START need=300: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J05_CTRL_unspl.cnf
2026-11-30 01:51:49 PST END rc=10: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J05_CTRL_unspl.cnf
2026-11-30 01:51:49 PST START need=300: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J05_CTRL_unspl.cnf
2026-11-30 01:51:49 PST END rc=10: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J05_CTRL_unspl.cnf
2026-11-30 01:51:49 PST START need=300: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J05_CTRL_unspl.cnf
2026-11-30 01:51:49 PST END rc=10: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J05_CTRL_unspl.cnf
2026-11-30 01:51:49 PST START need=300: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J05_CTRL_unspl.cnf
2026-11-30 01:51:50 PST END rc=10: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J05_CTRL_unspl.cnf
2026-11-30 01:51:50 PST START need=300: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J05_CTRL_unspl.cnf
2026-11-30 01:51:50 PST END rc=10: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J05_CTRL_unspl.cnf
2026-11-30 01:51:50 PST START need=300: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J05_CTRL_unspl.cnf
2026-11-30 01:51:50 PST END rc=10: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J05_CTRL_unspl.cnf
2026-11-30 01:51:50 PST START need=300: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J05_CTRL_unspl.cnf
2026-11-30 01:51:50 PST END rc=10: /workspace/tools/sms/cadical_sms/build/cadical /tmp/D6PILOT/cnf/J05_CTRL_unspl.cnf
2026-11-30 01:51:50 PST START need=250: /workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true /tmp/D6PILOT/cnf/J06_P0_r12.cnf /tmp/D6PILOT/lrat/J06_P0_r12.lrat
2026-11-30 01:51:50 PST END rc=20: /workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true /tmp/D6PILOT/cnf/J06_P0_r12.cnf /tmp/D6PILOT/lrat/J06_P0_r12.lrat
2026-11-30 01:51:50 PST START need=400: /workspace/tools/cake_lpr/cake_lpr_safe /tmp/D6PILOT/cnf/J06_P0_r12.cnf /tmp/D6PILOT/lrat/J06_P0_r12.lrat
2026-11-30 01:51:51 PST END rc=0: /workspace/tools/cake_lpr/cake_lpr_safe /tmp/D6PILOT/cnf/J06_P0_r12.cnf /tmp/D6PILOT/lrat/J06_P0_r12.lrat
2026-11-30 01:51:51 PST START need=300: /workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true /tmp/D6PILOT/cnf/J07_P10.cnf /tmp/D6PILOT/lrat/J07_P10.lrat
2026-11-30 01:51:51 PST END rc=20: /workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true /tmp/D6PILOT/cnf/J07_P10.cnf /tmp/D6PILOT/lrat/J07_P10.lrat
2026-11-30 01:51:51 PST START need=600: /workspace/tools/cake_lpr/cake_lpr_safe /tmp/D6PILOT/cnf/J07_P10.cnf /tmp/D6PILOT/lrat/J07_P10.lrat
2026-11-30 01:51:51 PST END rc=0: /workspace/tools/cake_lpr/cake_lpr_safe /tmp/D6PILOT/cnf/J07_P10.cnf /tmp/D6PILOT/lrat/J07_P10.lrat
2026-11-30 01:51:52 PST START need=400: /workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true /tmp/D6PILOT/cnf/J08_P2.cnf /tmp/D6PILOT/lrat/J08_P2.lrat
2026-11-30 01:51:52 PST END rc=20: /workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true /tmp/D6PILOT/cnf/J08_P2.cnf /tmp/D6PILOT/lrat/J08_P2.lrat
2026-11-30 01:51:52 PST START need=600: /workspace/tools/cake_lpr/cake_lpr_safe /tmp/D6PILOT/cnf/J08_P2.cnf /tmp/D6PILOT/lrat/J08_P2.lrat
2026-11-30 01:51:52 PST END rc=0: /workspace/tools/cake_lpr/cake_lpr_safe /tmp/D6PILOT/cnf/J08_P2.cnf /tmp/D6PILOT/lrat/J08_P2.lrat
2026-11-30 01:51:53 PST START need=400: /workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true /tmp/D6PILOT/cnf/J09_P4.cnf /tmp/D6PILOT/lrat/J09_P4.lrat
2026-11-30 01:51:53 PST END rc=20: /workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true /tmp/D6PILOT/cnf/J09_P4.cnf /tmp/D6PILOT/lrat/J09_P4.lrat
2026-11-30 01:51:53 PST START need=600: /workspace/tools/cake_lpr/cake_lpr_safe /tmp/D6PILOT/cnf/J09_P4.cnf /tmp/D6PILOT/lrat/J09_P4.lrat
2026-11-30 01:51:53 PST END rc=0: /workspace/tools/cake_lpr/cake_lpr_safe /tmp/D6PILOT/cnf/J09_P4.cnf /tmp/D6PILOT/lrat/J09_P4.lrat
2026-11-30 01:51:54 PST START need=400: /workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true /tmp/D6PILOT/cnf/J10_P9_corr.cnf /tmp/D6PILOT/lrat/J10_P9_corr.lrat
2026-11-30 01:51:54 PST END rc=20: /workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true /tmp/D6PILOT/cnf/J10_P9_corr.cnf /tmp/D6PILOT/lrat/J10_P9_corr.lrat
2026-11-30 01:51:54 PST START need=800: /workspace/tools/cake_lpr/cake_lpr_safe /tmp/D6PILOT/cnf/J10_P9_corr.cnf /tmp/D6PILOT/lrat/J10_P9_corr.lrat
2026-11-30 01:51:54 PST END rc=0: /workspace/tools/cake_lpr/cake_lpr_safe /tmp/D6PILOT/cnf/J10_P9_corr.cnf /tmp/D6PILOT/lrat/J10_P9_corr.lrat
2026-11-30 01:51:55 PST START need=400: /workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true /tmp/D6PILOT/cnf/J11_P3b_maxcut.cnf /tmp/D6PILOT/lrat/J11_P3b_maxcut.lrat
2026-11-30 01:51:55 PST END rc=20: /workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true /tmp/D6PILOT/cnf/J11_P3b_maxcut.cnf /tmp/D6PILOT/lrat/J11_P3b_maxcut.lrat
2026-11-30 01:51:55 PST START need=800: /workspace/tools/cake_lpr/cake_lpr_safe /tmp/D6PILOT/cnf/J11_P3b_maxcut.cnf /tmp/D6PILOT/lrat/J11_P3b_maxcut.lrat
2026-11-30 01:51:55 PST END rc=0: /workspace/tools/cake_lpr/cake_lpr_safe /tmp/D6PILOT/cnf/J11_P3b_maxcut.cnf /tmp/D6PILOT/lrat/J11_P3b_maxcut.lrat
2026-11-30 01:51:55 PST START need=500: /workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true /tmp/D6PILOT/cnf/J12_P9b_maxcl.cnf /tmp/D6PILOT/lrat/J12_P9b_maxcl.lrat
2026-11-30 01:51:55 PST END rc=20: /workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true /tmp/D6PILOT/cnf/J12_P9b_maxcl.cnf /tmp/D6PILOT/lrat/J12_P9b_maxcl.lrat
2026-11-30 01:51:55 PST START need=800: /workspace/tools/cake_lpr/cake_lpr_safe /tmp/D6PILOT/cnf/J12_P9b_maxcl.cnf /tmp/D6PILOT/lrat/J12_P9b_maxcl.lrat
2026-11-30 01:51:55 PST END rc=0: /workspace/tools/cake_lpr/cake_lpr_safe /tmp/D6PILOT/cnf/J12_P9b_maxcl.cnf /tmp/D6PILOT/lrat/J12_P9b_maxcl.lrat
2026-11-30 01:51:56 PST START need=500: /workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true /tmp/D6PILOT/cnf/J13_P3.cnf /tmp/D6PILOT/lrat/J13_P3.lrat
2026-11-30 01:51:57 PST END rc=20: /workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true /tmp/D6PILOT/cnf/J13_P3.cnf /tmp/D6PILOT/lrat/J13_P3.lrat
2026-11-30 01:51:57 PST START need=800: /workspace/tools/cake_lpr/cake_lpr_safe /tmp/D6PILOT/cnf/J13_P3.cnf /tmp/D6PILOT/lrat/J13_P3.lrat
2026-11-30 01:51:57 PST END rc=0: /workspace/tools/cake_lpr/cake_lpr_safe /tmp/D6PILOT/cnf/J13_P3.cnf /tmp/D6PILOT/lrat/J13_P3.lrat
2026-11-30 01:51:57 PST START need=500: /workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true /tmp/D6PILOT/cnf/J14_P5.cnf /tmp/D6PILOT/lrat/J14_P5.lrat
2026-11-30 01:51:57 PST END rc=20: /workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true /tmp/D6PILOT/cnf/J14_P5.cnf /tmp/D6PILOT/lrat/J14_P5.lrat
2026-11-30 01:51:57 PST START need=800: /workspace/tools/cake_lpr/cake_lpr_safe /tmp/D6PILOT/cnf/J14_P5.cnf /tmp/D6PILOT/lrat/J14_P5.lrat
2026-11-30 01:51:58 PST END rc=0: /workspace/tools/cake_lpr/cake_lpr_safe /tmp/D6PILOT/cnf/J14_P5.cnf /tmp/D6PILOT/lrat/J14_P5.lrat
2026-11-30 01:51:58 PST START need=500: /workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true /tmp/D6PILOT/cnf/J15_P7.cnf /tmp/D6PILOT/lrat/J15_P7.lrat
2026-11-30 01:51:59 PST END rc=20: /workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true /tmp/D6PILOT/cnf/J15_P7.cnf /tmp/D6PILOT/lrat/J15_P7.lrat
2026-11-30 01:51:59 PST START need=1000: /workspace/tools/cake_lpr/cake_lpr_safe /tmp/D6PILOT/cnf/J15_P7.cnf /tmp/D6PILOT/lrat/J15_P7.lrat
2026-11-30 01:51:59 PST END rc=0: /workspace/tools/cake_lpr/cake_lpr_safe /tmp/D6PILOT/cnf/J15_P7.cnf /tmp/D6PILOT/lrat/J15_P7.lrat
2026-11-30 01:52:00 PST START need=500: /workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true /tmp/D6PILOT/cnf/J16_P6.cnf /tmp/D6PILOT/lrat/J16_P6.lrat
2026-11-30 01:52:01 PST END rc=20: /workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true /tmp/D6PILOT/cnf/J16_P6.cnf /tmp/D6PILOT/lrat/J16_P6.lrat
2026-11-30 01:52:01 PST START need=1000: /workspace/tools/cake_lpr/cake_lpr_safe /tmp/D6PILOT/cnf/J16_P6.cnf /tmp/D6PILOT/lrat/J16_P6.lrat
2026-11-30 01:52:01 PST END rc=0: /workspace/tools/cake_lpr/cake_lpr_safe /tmp/D6PILOT/cnf/J16_P6.cnf /tmp/D6PILOT/lrat/J16_P6.lrat
2026-11-30 01:52:03 PST START need=600: /workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true /tmp/D6PILOT/cnf/J17_P6b_peak.cnf /tmp/D6PILOT/lrat/J17_P6b_peak.lrat
2026-11-30 01:52:03 PST END rc=20: /workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true /tmp/D6PILOT/cnf/J17_P6b_peak.cnf /tmp/D6PILOT/lrat/J17_P6b_peak.lrat
2026-11-30 01:52:03 PST START need=1200: /workspace/tools/cake_lpr/cake_lpr_safe /tmp/D6PILOT/cnf/J17_P6b_peak.cnf /tmp/D6PILOT/lrat/J17_P6b_peak.lrat
2026-11-30 01:52:03 PST END rc=0: /workspace/tools/cake_lpr/cake_lpr_safe /tmp/D6PILOT/cnf/J17_P6b_peak.cnf /tmp/D6PILOT/lrat/J17_P6b_peak.lrat
2026-11-30 01:52:03 PST START need=600: /workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true /tmp/D6PILOT/cnf/J18_P8.cnf /tmp/D6PILOT/lrat/J18_P8.lrat
2026-11-30 01:52:04 PST END rc=20: /workspace/tools/sms/cadical_sms/build/cadical -q --lrat=true --binary=true /tmp/D6PILOT/cnf/J18_P8.cnf /tmp/D6PILOT/lrat/J18_P8.lrat
2026-11-30 01:52:04 PST START need=1200: /workspace/tools/cake_lpr/cake_lpr_safe /tmp/D6PILOT/cnf/J18_P8.cnf /tmp/D6PILOT/lrat/J18_P8.lrat
2026-11-30 01:52:04 PST END rc=0: /workspace/tools/cake_lpr/cake_lpr_safe /tmp/D6PILOT/cnf/J18_P8.cnf /tmp/D6PILOT/lrat/J18_P8.lrat
```
