import hashlib, json, re
from pathlib import Path

here=Path(__file__).resolve().parent
parent=here.parent
older=parent/"erdos151-support29-quartet-last-three"
all_last=set((older/"PREVIOUS.log").read_text().split("Remaining: ")[1].strip().split(","))
old17=set((older/"ROSTER.txt").read_text().split())
latest={"003300":parent/"erdos151-support29-quartet-word-003300","303300":parent/"erdos151-support29-quartet-word-303300","033330":here}
assert len(all_last)==20 and len(old17)==17 and all_last-old17==set(latest)
receipt=json.loads((here/"AUDIT.json").read_text())
assert receipt["previous_total"]==953 and receipt["previous_disjoint_additions"]==17 and receipt["total_excluded"]==973 and receipt["remaining"]==[]
assert hashlib.sha256((older/"packet-mate.js").read_bytes()).hexdigest()==receipt["solver_sha256"]
base=json.loads((here/"BASE-REGISTER.json").read_text())["033330"]
actual=json.loads((here/"SHAPES-QPATH.json").read_text())["033330"]
assert actual==[x for x in base if sum(int(v.split(":")[1]) for v in x.split(",") if v)<=3]
for w,location in latest.items():
 t=(location/f"WORD-{w}.log").read_text()
 assert t.strip().endswith(f"PASS scoped packet and typed completion replay 9-9-10-10\nCOLD_COMPLETE {w}")
 a=re.findall(rf"^9-9-10-10 statuses {w} packet mode ([01]) raw (\d+) (.+) unique (\d+) sha256 ([a-f0-9]{{64}})$",t,re.M)
 data=receipt["final_words"][w]
 assert len(a)==2 and a[0][1:]==a[1][1:] and (int(a[0][3]),a[0][4])==(data["seeds"],data["digest"])
 reps=re.search(rf"^9-9-10-10 statuses {w} fixed-exception signed-isomorphism reps (\d+)$",t,re.M)
 assert int(reps.group(1))==data["orbit_representatives"]
 for mode in range(2):
  line=re.search(rf"^9-9-10-10 statuses {w} completion mode {mode} (\{{.*\}})$",t,re.M)
  stat=json.loads(line.group(1))
  assert stat==data["completion"][mode] and not stat["cap"] and not stat["whole"]
  assert f"Fano flag positive signed typed-completion passes mode {mode}" in t
print("973/973 in the selected roster; zero words unresolved.")
