# Forward-fix build progress

Recorded from this lane’s two full sequential replays on bakkie. All 33 modules and both audits were run
from scratch in each replay, one Lean process at a time (`-j1`). The replay script itself is unchanged.

| Module / audit | Run 1 rc | Run 1 seconds | Run 1 VmHWM MiB | Run 2 rc | Run 2 seconds | Run 2 VmHWM MiB |
|---|---:|---:|---:|---:|---:|---:|
| KGen.CCKP43M.Defs_A | 0 | 2.8 | 901.8 | 0 | 0.9 | 902.4 |
| KGen.CCKP43M.Defs_B | 0 | 1.0 | 902.8 | 0 | 1.1 | 902.9 |
| KGen.CCKP43M.BipartitePath | 0 | 1.5 | 910.5 | 0 | 1.5 | 912.5 |
| KGen.CCKP43M.Special_A | 0 | 1.1 | 912.3 | 0 | 1.1 | 912.2 |
| KGen.CCKP43M.Special_B | 0 | 1.1 | 912.7 | 0 | 1.1 | 904.4 |
| KGen.CCKP43M.PathLemma_A | 0 | 1.2 | 910.4 | 0 | 1.2 | 908.9 |
| KGen.CCKP43M.PathLemma_B | 0 | 2.3 | 945.7 | 0 | 2.4 | 945.7 |
| KGen.CCKP43M.Claims44_Helpers | 0 | 1.4 | 914.2 | 0 | 1.4 | 914.2 |
| KGen.CCKP43M.Claim44 | 0 | 2.4 | 923.8 | 0 | 2.4 | 923.9 |
| KGen.CCKP43M.Claim45 | 0 | 1.7 | 913.6 | 0 | 1.6 | 921.8 |
| KGen.CCKP43M.Claim46_Sub1 | 0 | 1.5 | 912.9 | 0 | 1.5 | 912.9 |
| KGen.CCKP43M.Claim46_Sub2 | 0 | 2.0 | 923.8 | 0 | 2.0 | 931.1 |
| KGen.CCKP43M.Main | 0 | 1.1 | 910.3 | 0 | 1.1 | 901.7 |
| KGen.CycleInterp_Perm | 0 | 3.5 | 889.7 | 0 | 3.7 | 889.7 |
| KGen.CycleInterp_Main | 0 | 3.9 | 902.1 | 0 | 3.9 | 897.1 |
| KGen.Defs | 0 | 0.8 | 896.6 | 0 | 0.8 | 896.6 |
| KGen.HamAvg | 0 | 1.3 | 900.4 | 0 | 1.3 | 900.4 |
| KGen.TutteBergeEasy | 0 | 1.6 | 910.2 | 0 | 1.6 | 910.7 |
| KGen.TutteBerge | 0 | 1.6 | 926.7 | 0 | 1.6 | 937.3 |
| KGen.UnifiedAccounting | 0 | 1.9 | 918.0 | 0 | 1.8 | 926.3 |
| KGen.LargeD_Step3 | 0 | 1.2 | 911.0 | 0 | 1.2 | 911.0 |
| KGen.SmallD_Bounds | 0 | 4.1 | 1041.8 | 0 | 4.2 | 1031.7 |
| KGen.SmallD_T0Bounds | 0 | 3.8 | 1043.9 | 0 | 3.8 | 1044.2 |
| KGen.Step5Bipartite | 0 | 1.2 | 910.4 | 0 | 1.2 | 923.1 |
| KGen.SmallD_Realize | 0 | 1.4 | 928.3 | 0 | 1.4 | 921.5 |
| KGen.SmallD_Closure | 0 | 1.1 | 907.7 | 0 | 1.1 | 907.6 |
| KGen.SmallD_Forest | 0 | 2.0 | 931.3 | 0 | 2.1 | 926.5 |
| KGen.SmallD_PermLift | 0 | 1.4 | 910.8 | 0 | 1.4 | 910.8 |
| KGen.SmallD_Refute | 0 | 1.6 | 920.5 | 0 | 1.6 | 920.4 |
| KGen.Main | 0 | 0.6 | 896.8 | 0 | 0.6 | 888.7 |
| KGen.Sanity_HairyK | 0 | 1.7 | 929.7 | 0 | 1.8 | 929.6 |
| KGen.Stability | 0 | 1.3 | 920.4 | 0 | 1.3 | 910.7 |
| KGen.StabilityUnique | 0 | 2.1 | 940.0 | 0 | 2.0 | 933.5 |
| audit:CheckAxioms | 0 | 0.5 | 870.1 | 0 | 0.5 | 871.1 |
| audit:AuditTypes | 0 | 0.6 | 881.7 | 0 | 0.6 | 881.6 |

The raw replay logs, full console outputs, invocation records and unmodified VmHWM tables are under
`audit/rebuild/run1/` and `audit/rebuild/run2/` (paths relative to the dossier).
The replay script labels nonempty informational `#print axioms` stdout as `WARN`; those messages are not build failures.
