#!/bin/bash
# V3 hygiene over the 105 K4D11 sources (native, Neon review pending): no sorry / admit / native_decide /
# axiom declarations / unsafe / implemented_by / extern / debug.skipKernelTC; lists every `decide` use for review
# (decide only on concrete Fin data).
cd /workspace/research/STRC6/k4d11/src
F=$(for m in $(cat ../replay_modules.txt); do echo "$(echo $m | tr . /).lean"; done)
bad=$(grep -nE '\bsorry\b|\badmit\b|native_decide|\baxiom\b|Lean\.ofReduceNat|@\[csimp|\bopaque\b|\bpartial\b|\bunsafe\b|implemented_by|@\[extern|skipKernelTC|Lean\.ofReduceBool' $F | grep -v '^\S*:[0-9]*:\s*--')
echo "files: $(echo $F | wc -w)"
if [ -n "$bad" ]; then echo "$bad"; echo "HYGIENE FAIL"; exit 1; fi
echo "decide uses: $(grep -ow 'decide' $F | wc -l) occurrences"
grep -hoE '\(by decide : [^)]*\)|by decide' $F | sort | uniq -c | sort -rn | head -20
echo "HYGIENE PASS (0 sorry/admit/native_decide/axiom/unsafe)"
echo "set_option lines:"; grep -nE '^set_option' $F | grep -v unusedSectionVars | sed 's/^/  /' | sort | uniq | head -200
