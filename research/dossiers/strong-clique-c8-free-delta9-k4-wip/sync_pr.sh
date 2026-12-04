#!/bin/bash
# Sync STRC6/k4d9 into the draft PR worktree, commit (Derek Blair), push. Never merge.
set -e
S=/workspace/research/STRC6/k4d9; R=/workspace/k4d9_wt; D=$R/research/dossiers/strong-clique-c8-free-delta9-k4-wip
mkdir -p $D; (cd $S && tar cf - --exclude=__pycache__ --exclude='*.pyc' --exclude='*.pkl' --exclude=./lean_probe/src/K4D10M --exclude=./lean_probe/src/K4D10S --exclude=./lean_probe/src/K4D10F --exclude=./lean_probe/src/K4D10G --exclude=./lean_probe/src/KGen --exclude=./lean_probe/src/KGLow --exclude=./lean_probe/src/K4D10W --exclude=./lean_probe/src/K4D10X --exclude=./lean_probe/src/K4D10V .) | (cd $D && tar xf -)
cd $R && git add -A research/dossiers/strong-clique-c8-free-delta9-k4-wip
git diff --cached --quiet && { echo nothing; exit 0; }
git -c user.name="Derek Blair" -c user.email="derekblair@protonmail.com" commit -qm "${1:-research (WIP): k4d9 update (native, Neon review pending)}"
git -c http.postBuffer=524288000 -c credential.helper='!f() { echo username=x-access-token; echo "password=$GITHUB_TOKEN"; }; f' push -q origin HEAD:dee/strong-clique-c8-free-delta9-k4-wip-20261203 2>&1 | tail -2
git log --format='%h %an' -1
