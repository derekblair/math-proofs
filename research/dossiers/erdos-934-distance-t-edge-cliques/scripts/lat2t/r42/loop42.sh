#!/bin/bash
# Round 42 loop: solve the (c6,e) compact pair LP with sharpened margins, sharpen every positive-Mub support profile, repeat.
cd "$(dirname "$0")"
for it in $(seq 1 ${ITERS:-12}); do
  prlimit --as=8000000000 env OMP_NUM_THREADS=1 LABELS=c6,e MUBPOS=/var/tmp/e934/r42_mubpos.pkl TAG=loop42 /var/tmp/e934/venv_opt/bin/python ../r41/lp41.py > /var/tmp/e934/r42_lp_it$it.log 2>&1
  obj=$(grep -o "max sum pi Mub = [-0-9.]*" /var/tmp/e934/r42_lp_it$it.log | head -1)
  sup=$(grep "^SUPPORT_MUPOS" /var/tmp/e934/r42_lp_it$it.log | cut -d' ' -f2)
  echo "it $it $obj support_mupos $sup" 
  [ -z "$sup" ] && break
  new=$(python3 -c "
import pickle,os;f='/var/tmp/e934/r42_mubpos.pkl';D=pickle.load(open(f,'rb')) if os.path.exists(f) else {};print(sum(1 for i in '$sup'.split(',') if int(i) not in D))")
  echo "   unsharpened support profiles: $new"
  [ "$new" = "0" ] && break
  prlimit --as=8000000000 env OMP_NUM_THREADS=1 TL=${TL:-60} /var/tmp/e934/venv_opt/bin/python sharpen42.py "$sup" 3 2>&1 | grep -v "^$"
done
