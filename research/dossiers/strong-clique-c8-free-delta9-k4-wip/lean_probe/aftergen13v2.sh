#!/bin/bash
# aftergen13: wait for gen1213; emit N13D6..9 + All13 (emitdlL S=1500 MOD=8000, A1-fixed); build them; then wait for the
# (2,5) chain (afterb3v2) and the N12 chain; then build Usc13, C16fin, F4, AxF4 (native)
cd /workspace/research/STRC6/k4d9/lean_probe
DL3=/workspace/research/STRC6/k4d9/b3d9/dl3; SRC=$PWD/src
while pgrep -f gen1213.sh >/dev/null; do sleep 60; done
grep -q "GEN1213 DONE" $DL3/gen1213.log || { echo "gen1213 not done"; exit 1; }
grep -q "FAIL n 13" $DL3/gen1213.log && { echo "gen1213 had FAIL"; exit 1; }
mkdir -p /tmp/emt13 && cd /tmp/emt13 || exit 1
for D in 6 7 8 9; do python3 $DL3/emitdlL.py $DL3/t13_$D.pkl 1500 16000 $SRC || exit 1; cp mods_N13D$D.txt $DL3/; done
cd /workspace/research/STRC6/k4d9/lean_probe
python3 $DL3/emitallL.py 13 34 9 $SRC/K4D9B/DL/All13.lean 6 4 || exit 1
cat $DL3/mods_N13D6.txt $DL3/mods_N13D7.txt $DL3/mods_N13D8.txt $DL3/mods_N13D9.txt > ../b3d9/n13_list.txt; echo K4D9B.DL.All13 >> ../b3d9/n13_list.txt
echo "emitted N13 $(date)"
./bldc25b.sh ../b3d9/n13_list.txt || { echo "n13 build FAIL"; exit 1; }
while pgrep -f "afterb3v2.sh|n12_list" >/dev/null; do sleep 60; done
./bldc25b.sh f4_list.txt
echo "AFTERGEN13 END rc=$? $(date)"
