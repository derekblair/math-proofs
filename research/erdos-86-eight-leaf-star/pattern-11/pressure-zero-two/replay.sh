#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE-SHA256SUMS
g++ -O3 -std=c++20 fast_rup.cc -o rup
g++ -O3 -std=c++20 outer_emit.cc -o outer_emit
g++ -O3 -std=c++20 outer_partition.cc -o outer_partition
g++ -O3 -std=c++20 audit-orbits.cc -o audit-orbits
for w in '0 1' '0 2' '0 3' '1 0';do
 python3 lowcase.py $w|./outer_emit >"low-${w// /-}.txt" 2>"low-${w// /-}.log"
done
python3 lowcase.py 0 0|./outer_partition >fresh-p0-census.txt
diff p0-census.txt fresh-p0-census.txt
for w in '0 1' '0 2' '0 3' '1 0';do python3 lowcase.py $w|./audit-orbits "low-${w// /-}.txt";done >fresh-p2-audit.txt
for w in '8' '6 2' '4 4' '4 2 2' '2 2 2 2';do python3 lowcase.py 0 0|./audit-orbits "p0-${w// /-}.txt" $w;done >fresh-p0-audit.txt
diff p2-audit.txt fresh-p2-audit.txt
diff p0-audit.txt fresh-p0-audit.txt
python3 chunks.py p2 >fresh-p2-cases.txt
python3 chunks.py p0 >fresh-p0-cases.txt
diff cases-p2.txt fresh-p2-cases.txt
diff cases-p0.txt fresh-p0-cases.txt
sort -nk3 cases-p2.txt | xargs -L1 -P "${JOBS:-4}" bash finite-case.sh
awk '$2 !~ /^p0-2-2-2-2-/' cases-p0.txt|sort -nk3|xargs -L1 -P "${JOBS:-4}" bash finite-case.sh
awk '$2 ~ /^p0-2-2-2-2-/' cases-p0.txt|xargs -L1 -P "${JOBS:-4}" bash p0-baseline.sh
{
 while read -r i n count;do cat "proof/$n.sha256";done <cases-p2.txt
 while read -r i n count;do
  if [[ "$n" == p0-2-2-2-2-* ]];then n=baseline-$n;fi
  cat "proof/$n.sha256"
 done <cases-p0.txt
} | diff CERTIFICATE-SHA256SUMS -
python3 verify-modular.py
awk '$2 ~ /^p0-2-2-2-2-/' cases-p0.txt|xargs -L1 -P "${JOBS:-4}" bash mod3-only-case.sh
cat proof/mod3-only-p0-2-2-2-2-*.sha256 |diff MOD3-CERTIFICATE-SHA256SUMS -
