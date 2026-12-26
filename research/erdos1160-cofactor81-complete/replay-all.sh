#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh ../erdos1160-cofactor81-normal/replay.sh
sh ../erdos1160-cofactor81-moving-monomial-heisenberg/replay.sh
sh ../erdos1160-cofactor81-moving-block/replay.sh
sh replay.sh
