"""Produce complete, immutable 23-bit owner lookup modules.
This only repacks data. The Lean owner theorems remain independent checks.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json, mmap, struct

WIDTH, GROUP, BITS = 256, 512, 23
MASK = (1 << BITS) - 1
B, M = 2**21, 3*2**21
WORDS = struct.Struct(f'<{WIDTH}I')

def choose(exprs, variable, lo=0):
    if len(exprs) == 1:
        return exprs[0]
    mid = len(exprs)//2
    return (f'(if {variable} < {lo+mid} then '
            f'{choose(exprs[:mid],variable,lo)} else '
            f'{choose(exprs[mid:],variable,lo+mid)})')

p = ArgumentParser()
p.add_argument("certificate", type=Path)
p.add_argument("out", type=Path, help="an empty existing directory")
a = p.parse_args()
if any(a.out.iterdir()):
    raise SystemExit("output directory must be empty")
registry = {}
totals = {}
def write(name, text):
    path = a.out/(name+".lean")
    raw = text.encode()
    path.write_bytes(raw)
    registry[path.name] = sha256(raw).hexdigest()

with a.certificate.open('rb') as f, mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as mm:
    if len(mm) != 4*(B+M):
        raise SystemExit("wrong certificate size")
    blob_hash = sha256(mm).hexdigest()
    names = []
    bodies = []
    for table,offset,size,lo,hi in [
        ("Shift",0,B,0,M+100000-1), ("Slot",B,M,0,M-1)
    ]:
        assert size % (GROUP*WIDTH) == 0 and 0 <= hi <= MASK
        table_names = []
        minv,maxv = hi,lo
        for page in range(size//(GROUP*WIDTH)):
            terms = []
            for j in range(GROUP):
                bank = GROUP*page+j
                values = WORDS.unpack_from(mm,4*(offset+WIDTH*bank))
                minimum,maximum = min(values),max(values)
                if not lo <= minimum <= maximum <= hi:
                    raise ValueError((table,bank,minimum,maximum))
                minv,maxv = min(minv,minimum),max(maxv,maximum)
                z=0
                for x in reversed(values):
                    z=(z<<BITS)|x
                cursor=z
                for x in values:
                    if cursor&MASK != x:
                        raise ValueError((table,bank,"roundtrip"))
                    cursor >>= BITS
                assert cursor == 0
                terms.append(f"0x{z:x}")
            name=f"Owner{table}{page:03d}"
            table_names.append(name)
            write(name, f"import Lean\nnamespace Haar319Row\ndef {name} (bank : Nat) : Nat :=\n  {choose(terms,'bank')}\nend Haar319Row\n")
        groups=choose([f"{n} (bank % {GROUP})" for n in table_names],"page")
        bodies.append(f"""def full{table} (i : Nat) : Nat :=
  if i < {size} then
    let bank := i / {WIDTH}
    let page := bank / {GROUP}
    (({groups}) >>> ({BITS} * (i % {WIDTH}))) % {MASK+1}
  else {size}
""")
        names.extend(table_names)
        totals[table]={"cells":size,"banks":size//WIDTH,"pages":len(table_names),"min":minv,"max":maxv}
write("Haar319OwnerMaps",''.join(f"import {n}\n" for n in names)+"\nnamespace Haar319Row\n"+"\n".join(bodies)+"end Haar319Row\n")
manifest={"raw_sha256":blob_hash,"width":WIDTH,"group":GROUP,"bits":BITS,
          "tables":totals,"lean_files":registry}
a.out.joinpath("manifest.json").write_text(json.dumps(manifest,sort_keys=True,indent=2)+"\n")
print(json.dumps({k:v for k,v in manifest.items() if k!="lean_files"},sort_keys=True))
