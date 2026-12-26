from pathlib import Path
import re
src=Path("classify-safe-heads.py").read_text()
keys={
'16[1,13]':'hot-r13-mixed',
'16[15[14[13[1]]]]':'path-x-k4',
'16[15[14[13[12[11[10[1]]]]]]]':'path-x-k7',
'16[15[14[13[12[11[10[9[1]]]]]]]]':'path-x-k8',
'16[15[14[13[12[11[10[9[8[1]]]]]]]]]':'path-x-k9',
'16[1,1,1,12]':'r12A',
'16[15[1,1,12]]':'r12B',
'16[15[1,13[12]]]':'r12C',
'16[15[14[1,12]]]':'r12D',
'16[1,14[13[12]]]':'r12E',
}
needle="   if extraHead:\n"
assert src.count(needle)==1
src=src.replace(needle,"   extraHead=extraHead or "+repr(keys)+".get(sig(N))\n"+needle)
S=re.compile(r"(gainHeads=\{q:sum\(a\['fork2'\] for a in out if a\['head2'\]==q\) for q in )\(([^)]*)\)")
src,n=S.subn(lambda m:m.group(1)+"("+m.group(2)+","+','.join(map(repr,keys.values()))+")",src);assert n==1
Path("classify-late.py").write_text(src)
