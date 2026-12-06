#!/usr/bin/env bash
# Run in a clean directory containing the named pinned source files.
set -euo pipefail
p=rank-eight-d160-
python3 "${p}prefix-parity-patch.py" "${p}audited-joint-moments.cpp" > parity.cpp
python3 "${p}linked-parity-patch.py" parity.cpp > linked.cpp
python3 "${p}opposite-subset-occupancy.py" linked.cpp > geom.cpp
python3 "${p}w9-project-two-pairs.py" geom.cpp > pair.cpp
python3 "${p}w9-two-pair-prefix.py" pair.cpp > pairprefix.cpp
python3 "${p}w9-two-unknown-pairs.py" pairprefix.cpp > unk.cpp
python3 "${p}w9-directional-minimum.py" <unk.cpp >dir.cpp
python3 "${p}opposite-weighted-mean-quota.py" dir.cpp >weight.cpp
python3 "${p}opposite-exact-mean-moments.py" weight.cpp >moment.cpp
python3 "${p}w9-required-circuit.py" moment.cpp >circuit.cpp
c++ -std=c++20 -O3 circuit.cpp -o w9-circuit
