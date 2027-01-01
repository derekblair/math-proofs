#!/usr/bin/env bash
# Rebuild the external evidence from the sources in this checkout.
# Supply a new absolute scratch directory outside the checkout.
set -euo pipefail
umask 077
if [[ $# != 1 || $1 != /* || -e $1 ]]; then
    echo 'usage: replay99.sh /new/absolute/scratch/path' >&2
    exit 2
fi
checks=$(cd "$(dirname "$0")" && pwd)
mkdir "$1"
cd "$1"
export TMPDIR="$PWD"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-4}"
mkdir h18 h19 low
for name in restore94 score96 priority99 spokes94 reverse99; do
    g++ -O3 -std=c++17 -march=native -fopenmp -Wall -Wextra -Werror "$checks/$name.cpp" -o "$name"
done
python3 -IB "$checks/positive97.py"
python3 -IB "$checks/cover98.py"
python3 -IB "$checks/models99.py"
python3 -IB "$checks/endpoint99.py"
python3 -IB "$checks/seeds94.py" >67.in
./restore94 <67.in >67.g 2>67.counts
./spokes94 --colour --free <67.g >67.free 2>67.progress
for pair in '18 34' '19 39' '19 40'; do
    read -r q e <<< "$pair"
    b=$q$e
    python3 -IB "$checks/outer96.py" "$q" "$e" >"$b.in"
    ./restore94 --cores <"$b.in" >"$b.cores" 2>"$b.corelog"
    if [[ $e != 40 ]]; then
        ./restore94 --range 0 128 <"$b.in" >"$b-pre.g" 2>"$b-pre.log"
        ./score96 "$q" "$e" --priority <"$b-pre.g" >"$b-pre.filtered" 2>"$b-pre.priority"
    fi
done
# Replace the only indirect outer batch by the computed 19/40 family.
test "$(sed -n '356p' 67.in)" = "25 67 6 6 10"
test "$(sed -n '11636p' 67.in)" = "19 40 -1"
{
    sed -n '357,11635p' 67.in
    echo '19 40 172534'
    cat 1940.cores
    sed -n '11637,$p' 67.in
    echo '0 0 0'
    cat 67.g
} | ./reverse99 67 >67.reverse

restore_span() {
    local q=$1 e=$2 dir=$3 a=$4 b=$5
    ./priority99 "$q" "$e" --range "$a" "$b" <"$q$e.cores" >"$dir/$a.g" 2>"$dir/$a.log"
}
restore_span 19 39 h19 0 128
for ((i=128; i<10447; i+=1024)); do
    restore_span 19 39 h19 "$i" "$((i+1024 < 10447 ? i+1024 : 10447))"
done
cmp h19/0.g 1939-pre.filtered
python3 -IB "$checks/merge99.py" 19 1939.cores h19 >1939.g 2>1939.log
./score96 19 39 <1939.g >1939.score
{ sed -n '2,$p' 1939.in; echo '0 0 0'; cat 1939.g; } | ./reverse99 68 >1939.reverse
python3 -IB "$checks/split99.py" 1939.g 1939-pre.filtered >1939.rest
./spokes94 --68 <1939-pre.filtered >1939-pre.out 2>1939-pre.cnt
./spokes94 --colour --68 <1939.rest >1939.out 2>1939.cnt
./spokes94 --colour --free68 <1939.g >1939.free 2>1939.progress

restore_span 18 34 h18 0 128
restore_span 18 34 h18 128 512
restore_span 18 34 h18 512 1024
restore_span 18 34 h18 1024 2048
cmp h18/0.g 1834-pre.filtered
python3 -IB "$checks/merge99.py" 18 1834.cores h18 --stop 2048 >1834.g 2>1834.log
./score96 18 34 <1834.g >1834.score
./spokes94 --colour --68 <1834.g >1834.out 2>1834.cnt
restore_span 18 34 low 0 23
restore_span 18 34 low 148637 148644
restore_span 18 34 low 151654 151668
restore_span 18 34 low 153688 153706
python3 -IB "$checks/leaf99.py" . >both.g 2>leaf.log
./priority99 18 34 --extreme <1834.cores >extreme.g 2>extreme.log
python3 -IB "$checks/combined99.py" . >combined.g 2>combined.log
for b in both extreme; do
    ./score96 18 34 <"$b.g" >"$b.score"
    ./spokes94 --68 <"$b.g" >"$b.out" 2>"$b.cnt"
    ./spokes94 --colour --free68 <"$b.g" >"$b.free" 2>"$b.progress"
done
./score96 18 34 <combined.g >combined.score
reverse_18() {
    local stem=$1
    shift
    { echo '18 34 160573'; cat 1834.cores; echo '19 40 172534'; cat 1940.cores
      echo '0 0 0'; cat "$stem.g"; } | ./reverse99 68 "$@" >"$stem.reverse"
}
reverse_18 both
reverse_18 combined --combined

# Complete the remaining 18/34 inputs in their filtered order.
mkdir tail
for ((i=0; i<156000; i+=2000)); do
    ./priority99 18 34 --remaining "$i" "$((i+2000))" <1834.cores >"tail/$i.g" 2>"tail/$i.log"
done
python3 -IB "$checks/tail99.py" . >all18.g 2>all18.log
./score96 18 34 <all18.g >all18.score
reverse_18 all18 --full
python3 -IB "$checks/tail99.py" . --reverse >all18.verified
./spokes94 --colour --68 <all18.g >all18.out 2>all18.cnt
./spokes94 --colour --free68 <all18.g >all18.free 2>all18.progress
./spokes94 --trace68 <all18.g >all18.plain 2>all18.trace
python3 -IB "$checks/miss99.py" . >all18.nines 2>all18.miss
python3 -IB "$checks/check99.py" .
