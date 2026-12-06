#!/usr/bin/env bash
set -euo pipefail
p=rank-eight-d160-
bash replay-w9-required-circuit-0932.sh
python3 "${p}w9-rank-seven-chart-split.py" circuit.cpp > common-rank-split.cpp
python3 "${p}w9-preserving-basis-prune.py" common-rank-split.cpp > common-rank-basis.cpp
python3 "${p}w9-preserving-plane-manifest.py" common-rank-basis.cpp > common-rank-key.cpp
c++ -std=c++20 -O3 common-rank-key.cpp -o w9-common-rank-key
python3 "${p}opposite-oriented-occupancy.py" common-rank-key.cpp > common-rank-key-orient.cpp
python3 "${p}opposite-occupancy-parity.py" common-rank-key-orient.cpp > common-rank-key-orient-parity.cpp
c++ -std=c++20 -O3 common-rank-key-orient-parity.cpp -o w9-common-rank-key-orient
