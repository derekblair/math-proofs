#!/bin/bash
export NEED=1000 SETUP=1 SRC=/workspace/research/STRC6/k4d9/lean_probe/src ODIR=/workspace/research/STRC6/k4d9_olean RESUME=1
for m in K4D9U3.CertE K4D9U3.V.F55_12_13.G0_777.Ctx K4D9U3.V.F55_12_13.G0_777.Part0; do
  /workspace/research/STRC6/k4d10/lean/c.sh $m | grep -E "^(rc=|VmHWM|error)" | head -20
done
echo PILOT END
