#!/bin/bash
# build every module of big9/build_list.txt not yet up to date (olean newer than source); restartable (native).
cd /workspace/research/STRC6/k4d10/big9
while read m; do
  src=../lean/src/${m//.//}.lean; o=/tmp/K4D10/olean/${m//.//}.olean
  [ -f $o ] && [ $o -nt $src ] && continue
  ./b9c.sh $m
done < build_list.txt
echo ALLDONE
