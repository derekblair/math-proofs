#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c FINAL_SOURCE.sha256
if [ ! -x ./shard ]; then c++ -std=c++20 -O3 -Wall -Wextra -Werror shard.cpp -o shard; fi
python3 snapshot.py live24 --bin ./shard
python3 tail_chain.py audit live24tail live24tail2 --upstream live24 --strict
