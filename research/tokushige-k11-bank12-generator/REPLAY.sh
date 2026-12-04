#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
p=../tokushige-k11-bank10-generator
(cd "$p" && sha256sum -c SOURCE.sha256)
got=$(cat "$p"/part-[1-3].lean append-[12].lean | sha256sum)
test "$got" = "d9e2a81fa3b8642f4cc28e4d9e337bf4197c837f0874d3239c20dc8e6a810669  -"
cat "$p"/part-[1-3].lean append-[12].lean | "${LEAN:-lean}" -j 1 -M 3000 --stdin
