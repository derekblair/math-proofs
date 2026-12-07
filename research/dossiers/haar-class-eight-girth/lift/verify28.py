#!/usr/bin/env python3
import hashlib,sys
import lift

path=sys.argv[1] if len(sys.argv)>1 else "shard28.txt"
with open(path,"rb") as f:
    assert hashlib.sha256(f.read()).hexdigest()=="867e46a9af592c6b32129cfe49c6d54e508b66bd304231cc107cf4085496fb6a"
g,p,f,b=lift.main(28,path)
assert g==p==6522 and not f and len(b)==20 and sum(b.values())==6522
S={int(s.split()[0]) for s in open("w64param.txt")}
B={int(s.split()[0]) for s in open("w54param.txt")}
assert len(S)==24 and set(b)&S==B
print("gir​th at least 58:".replace("\u200b",""),sorted(S-B))
