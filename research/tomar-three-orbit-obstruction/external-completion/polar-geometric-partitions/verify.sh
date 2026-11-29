#!/bin/bash
set -eo pipefail
g++ -O3 -std=c++17 enum.cpp -o enum
./enum > cocliques.txt
python3 -I orbit_file.py
g++ -O3 -std=c++17 covergeo.cpp -o covergeo
./covergeo 0 < orbit0.txt > geopart0.txt
python3 -I geo.py
python3 -I data.py
g++ -O3 -std=c++17 test_masks.cpp -o test_masks
for i in $(seq 0 6); do echo "Orbit $i"; ./test_masks < "geo$i.txt"; done
python3 -I lin2.py
