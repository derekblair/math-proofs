from verify_other import k_forms,replay,Path,json,Counter
path=(-1,0,0,-1,0,-1)
want={(s,b)for s,b in k_forms(3)if s!=path}
assert len(want)==56
seen=set();count=Counter()
for l in Path('sparse.jsonl').read_text().splitlines():
 s,b,t=json.loads(l);s=tuple(s);b=tuple(tuple(tuple(a)for a in c)for c in b)
 assert (s,b)in want-seen
 seen.add((s,b));count.update(replay(s,b,t))
assert seen==want
print('verified',len(seen),'envelopes',dict(count))
