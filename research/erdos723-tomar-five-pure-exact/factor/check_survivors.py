from pathlib import Path
import re,subprocess,sys
names=sys.argv[1:] or [f'{i:02}' for i in range(16)]
p=Path('survivors');p.mkdir(exist_ok=True)
for k in names:
    src=Path(f'logs/{k}.log').read_text()
    for pos,*v in [m.split() for m in re.findall(r"^PASS_MATCHED exterior (\d+ internal (?:\d+ ){5})$",src,re.M)]:
        assert v[0]=='internal' and len(v)==6
        s=subprocess.run(['./full_gate','exterior',k,pos,*v[1:]],check=True,capture_output=True,text=True).stdout
        loc=p/f'{k}-{pos}-{"".join(v[1:])}.log'
        loc.write_text(s)
        print(s.splitlines()[-1])
