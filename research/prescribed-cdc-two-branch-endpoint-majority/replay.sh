#!/usr/bin/env bash
set -euo pipefail
D=$(cd -- "$(dirname -- "$0")" && pwd); cd "$D"; sha256sum -c SOURCE.sha256
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT; cd "$tmp"
for f in proper-producer proper-audit isolate-min colour4 pointed5 check5 project4 min32 narrow128 compress verify-cover narrow-majority; do
  "${CXX:-g++}" -O3 -std=c++20 "$D/$f.cpp" -o "$f"
done
"${LEAN:-lean}" "$D/ScalarSlice.lean"
./proper-producer 5 15000000 2000 >producer.log
printf '%s\n' '03c85662313d3a374b255c8f5798d4a9fe9652bf74453b2f4ccb92f4c7ee30e5  BASIS.out' 'eb49e1481399aeb28fef6c2510b847fed279de9d8358e78d1463a42ca224d756  WITNESSES.txt' | sha256sum -c -
./proper-audit BASIS.out WITNESSES.txt
python3 "$D/literal.py" BASIS.out WITNESSES.txt
./isolate-min BASIS.out WITNESSES.txt 80000000 >isolate.log
grep -F 'COMPLETE unequal isolated marks 33800850 exact joins 0 Kneser skips 0 pure exceptions; exact minimum 584' isolate.log
./colour4 states.txt labelled.txt trans.txt recipes.txt
./pointed5 states.txt 40000000 18000 >proper5.log
grep -F 'COMPLETE exact proper5 width<=64 feasible pointed states 0' proper5.log
./check5 POINTED.out states.txt
python3 "$D/Prep31.py" states.txt POINTED.out > proper31.txt
printf '%s\n' '3f18ee9683a2d071d8f9b0f2f350c0859a7109e0ea78ba3f7fcb49c6120ae520  proper31.txt' | sha256sum -c -
./min32 proper31.txt | tee min32.log
grep -F 'exact general Kfree minimum32; 2826620' min32.log
python3 "$D/project3.py"
./project4
python3 "$D/Prep128.py" states.txt POINTED.out > proper128.txt
./narrow128 proper128.txt 128 80000000 60000 >narrow.log
grep -F 'COMPLETE exact 22987154 scalar 115541791 orbit 138528945 states 1792 wide 22934446 periodic 292' narrow.log
./compress NARROW.out 5000 600000 128
printf '%s\n' 'd2c0d39d0f0c4c323e3e8bab182f44a569d91a0b84b1d9ceb1fea6c2b491913b  NARROW.out' '90d67f7b605661045e03509c82adfb5fb49b5bd3de0a1ad09e08adae1810e254  MINIMUM.out' '6d3224cf89d15dc1523f55cdd1b71cdbd82ea06ea7f2a9f2b09ce47c6e87dd12  MINIMUM-COVER.out' | sha256sum -c -
./verify-cover NARROW.out MINIMUM.out MINIMUM-COVER.out
./narrow-majority MINIMUM.out 85000000 >terminal.log
grep -F 'COMPLETE narrow128 endpoint 345 basis orbits 34978140 exact products; min 572, pure exceptions 0' terminal.log
echo 'BOTH SCOPED TWO-BRANCH ENDPOINT GATES CHECKED'
