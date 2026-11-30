#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" Bounds.lean
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
python3 tt-groups.py > "$tmp/groups"
for s in tt tt-audit active active-audit; do
  "${CXX:-c++}" -O3 -std=c++20 "$s.cpp" -o "$tmp/$s"
done
cd "$tmp"
./tt < groups > tt.1
./tt-audit < groups > tt.2
cmp tt.1 tt.2
./active < tt.1 > active.1
./active-audit < tt.2 > active.2
cmp active.1 active.2
awk '
  NF==4{n++}
  NF==3{
    split($2,w,"/")
    if(w[2]!=268435456)exit 1;
    if(n==1 && w[1]>50331648)exit 1;
    if(n==2 && $1>=4 && w[1]>50069504)exit 1;
  }
  END{if(n!=2 || NR!=26)exit 1}
' active.1
cat active.1
