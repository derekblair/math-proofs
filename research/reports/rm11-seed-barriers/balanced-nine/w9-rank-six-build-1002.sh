#!/usr/bin/env bash
set -euo pipefail
p=rank-eight-d160-
bash w9-preserving-build-0942.sh
python3 "${p}w9-correction-first.py" common-rank-key-orient-parity.cpp > common-rank-correction-first.cpp
python3 "${p}w9-preserving-rank-six.py" common-rank-correction-first.cpp > common-preserving-rank-six.cpp
c++ -std=c++20 -O3 common-preserving-rank-six.cpp -o w9-common-preserving-rank-six
python3 "${p}w9-rank-six-saturated-relations.py" common-preserving-rank-six.cpp > rank-six-saturated.cpp
c++ -std=c++20 -O3 rank-six-saturated.cpp -o w9-rank-six-saturated
