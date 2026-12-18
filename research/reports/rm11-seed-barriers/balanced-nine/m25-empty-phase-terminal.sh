#!/usr/bin/env bash
set -euo pipefail
[[ ! -s "$1" ]]
read -r stamp <"$2"
[[ "$stamp" =~ ^dual\ rank\ [0-9]+\ assignments\ [0-9]+\ bent\ [0-9]+\ moments\ 0\ max-free\ 0$ ]]
printf '%s\n' "$stamp" 'phases 0 divisible 0 origin and mod8 moments 0 max-free 0 hist []' 'terminal branches 0 matches 0 pins 0'
