"""Rejection certificates on the nineteen controls from §1053.

Group ordered eight-row packs by one set of columns and the positions that
miss it. A bit mask on the 8 by 25 rectangle tests many packs at once.
"""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from root69_114 import cuts, independent_sets, maximal, avoiding, choices


def groups():
    _,tables = cuts()
    costs = Counter()
    for num,g in enumerate(tables):
        sets = independent_sets(g,7)
        rows = sorted(m for group in sets for m in group if maximal(g,m))
        tags = list(avoiding(rows,sets[7],25))
        assert all(t or any(not m & a for a in sets[6]) for t,m in zip(tags,rows,strict=True))
        # A column set of size k must not be missed at 9-k positions.
        # Cache a witness by the union of the selected rows.
        bins = defaultdict(list)
        cache = {}
        sizes = Counter()
        for ids in choices(tags):
            xs = sorted((rows[i] for i in ids),key=lambda x:(x.bit_count(),x))
            d = sum(map(int.bit_count,xs))
            key = sum(x<<(25*i) for i,x in enumerate(xs))
            assert d in (55,56) and len(xs)==8
            for k in range(6,0,-1):
                for subset in combinations(range(8),9-k):
                    u = 0
                    for i in subset:
                        u |= xs[i]
                    if (u,k) not in cache:
                        cache[u,k] = next((m for m in sets[k] if not m & u),0)
                    j = cache[u,k]
                    if j:
                        rect = sum(j<<(25*i) for i in subset)
                        assert not key & rect
                        bins[j,k,subset,rect].append(key)
                        break
                else:
                    continue
                sizes[k] += 1
                costs[d,k] += 1
                break
            else:
                assert d==56
                costs[d,0] += 1
        print(num,len(bins),sorted(sizes.items()),flush=True)
        yield g,bins
    print('length and size of witness (zero for survivor)',sorted(costs.items()))
    assert sum(costs.values())==35381 and costs[56,0]==57


def emit(folder):
    chunks = [[]]
    size = templates = 0
    for g,bins in groups():
        templates += len(bins)
        seen = set()
        for (j,k,subset,rect),keys in sorted(bins.items()):
            assert len(set(keys))==len(keys) and not seen.intersection(keys)
            seen.update(keys)
            flags = str([i in subset for i in range(8)]).lower()
            for start in range(0,len(keys),400):
                part = keys[start:start+400]
                if size >= 3500:
                    chunks.append([])
                    size = 0
                data = ',\n    '.join(f'0x{x:x}' for x in sorted(part))
                chunks[-1].append(f'⟨{list(g)},{j},{k},{flags},[\n    {data}]⟩')
                size += len(part)+40
    print('distinct certificates, blocks, pages',templates,sum(map(len,chunks)),len(chunks))
    names = []
    for i,chunk in enumerate(chunks):
        names.append(f'RamseyReject{i:02d}C115')
        with (folder/(names[-1]+'.lean')).open('x') as out:
            print(f'''import MathProofs.Erdos151.RamseyMisses115
namespace Erdos151.Misses115
set_option maxHeartbeats 24000000
set_option maxRecDepth 16384
def page{i} : List Block :=
  ['''+',\n   '.join(chunk)+f''']
theorem ok{i} : page{i}.all Block.check = true := by decide +kernel
end Erdos151.Misses115''',file=out)
    with (folder/'RamseyReject115.lean').open('x') as out:
        for name in names:
            print('import MathProofs.Erdos151.'+name,file=out)
        print('namespace Erdos151.Misses115',file=out)
        print('def blocks := '+' ++ '.join(f'page{i}' for i in range(len(names))),file=out)
        print('theorem checked : blocks.all Block.check = true := by',file=out)
        print('  simp only [blocks,List.all_append,Bool.and_self,'+
              ','.join(f'ok{i}' for i in range(len(names)))+']',file=out)
        print('end Erdos151.Misses115',file=out)


if __name__=='__main__':
    if not __debug__ or len(sys.argv)!=2 or not Path(sys.argv[1]).is_absolute():
        raise SystemExit('usage: python3 -IB misses115.py /new/private/folder')
    output = Path(sys.argv[1])
    output.mkdir(mode=0o700)
    emit(output)
