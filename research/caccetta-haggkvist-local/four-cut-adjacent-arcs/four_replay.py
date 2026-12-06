from verify_other import k_forms,replay,Path,json,Counter
matching=(-1,0,0,0,0,-1)
want={(s,b)for s,b in k_forms(4) if s!=matching}
assert len(want)==58
seen=set();count=Counter()
for l in Path('four.jsonl').read_text().splitlines():
 s,b,t=json.loads(l);s=tuple(s);b=tuple(tuple(tuple(a)for a in c)for c in b)
 assert (s,b)in want-seen
 seen.add((s,b));count.update(replay(s,b,t))
assert seen==want
print('verified',len(seen),'envelopes',dict(count))
