#!/bin/bash
# ckpt.sh: one-line progress checkpoint of the B3 build lists into LOG.md (native)
cd /workspace/research/STRC6/k4d9/lean_probe
f=$(grep -h FAIL bldb3_w5a.log bldb3_w5b.log bldn11b.log bldb3_orch.log afterb3v3.log afteru12v2.log 2>/dev/null | tail -2 | tr '\n' ' ')
r=$(python3 -c "
d=set(l.split()[1] for l in open('bldb3.done') if l.startswith('rc=0'))
print(' '.join(f+'='+str(len([m for m in open('../b3d9/%s.txt'%f).read().split() if m not in d])) for f in ('b3_next5a','b3_next5b','b3_next5c','n11d89_list','b3_next4B')))")
a=$(tail -n1 afterb3v3.log 2>/dev/null | cut -c1-60); u=$(tail -n1 afteru12v2.log 2>/dev/null | cut -c1-60)
echo "- $(date +%H:%M) checkpoint: $r | afterb3v3: ${a:-waiting} | afteru12v2: ${u:-waiting} | FAIL: ${f:-none}" | tee -a /workspace/research/LOG.md
