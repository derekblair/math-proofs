"""Generate the complete pre-cap pocket lists of §255 and their Lean witnesses.

The Python join and coverage of the local records are external. Lean verifies
an independent eight or an isomorphism on every emitted candidate.
"""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import short_pockets as p
from pockets109 import isom
from pocket113 import entries


def generate(folder):
    tables = p.local_tables()
    fixed = p.lookup(tables)

    def pre_cap(graph, budget, counts, limit):
        choices = [(16+i,16+j) for i,j in combinations(range(6),2)
                   if set(p.PAIRS[i]).isdisjoint(p.PAIRS[j])]
        assert sum(map(int.bit_count,graph)) == 2*(limit-28-budget)
        for n in range(budget+1):
            for h in p.add_edges(graph,choices,n):
                if max(map(int.bit_count,h[16:])) <= 5:
                    counts['pre'] += 1
                    print(*h,file=stream)

    old = p.test_edges
    p.test_edges = pre_cap
    try:
        for lim in (79,80):
            with (folder / str(lim)).open('x') as stream:
                counts = Counter()
                for gaps in combinations_with_replacement(range(5),3):
                    if sum(gaps)+gaps[2] <= 2*(lim-76):
                        p.join(tables,fixed,gaps,counts,lim)
            print(lim,dict(counts),flush=True)
    finally:
        p.test_edges = old


def eights(g, mask=(1<<22)-1, n=8, acc=0):
    if not n:
        yield acc
        return
    while mask.bit_count() >= n:
        k = mask & -mask
        mask -= k
        yield from eights(g,mask & ~g[k.bit_length()-1],n-1,acc|k)


def matrix(g):
    assert len(g)==26 and all(0<=x<1<<26 for x in g)
    return sum(row << (26*i) for i,row in enumerate(g))


def witnesses(graphs,lim):
    bins = defaultdict(list)
    keep = []
    targets = [g for g,_,_ in list(entries())[:2]]
    for i,g in enumerate(graphs):
        found = False
        for w in eights(g):
            bins[w].append(i)
            found = True
        if not found:
            graph = p.restore(list(g))
            assert lim==79 and p.within_cap(graph,7)
            choices = [(k,order) for k,h in enumerate(targets) if (order:=isom(h,graph))]
            (k,order), = choices
            assert sorted(order)==list(range(26))
            assert all((targets[k][a]>>b&1)==(graph[order[a]]>>order[b]&1)
                       for a in range(26) for b in range(26))
            keep.append((matrix(graph),k,order))
    assert Counter(k for _,k,_ in keep)==({0:10,1:8} if lim==79 else {})
    used = set()
    batches = []
    for w,ix in sorted(bins.items(),key=lambda p:(-len(p[1]),p[0])):
        fresh = [i for i in ix if i not in used]
        if not fresh:
            continue
        used.update(fresh)
        pts = [j for j in range(22) if w>>j&1]
        square = sum(1<<(26*i+j) for i in pts for j in pts)
        assert len(pts)==8
        codes = [matrix(p.restore(list(graphs[i]))) for i in fresh]
        assert all(not code & square for code in codes)
        for start in range(0,len(codes),400):
            batches.append((pts,square,codes[start:start+400]))
    assert len(used)+len(keep)==len(graphs)
    print(lim,'candidates, eights rejected, survivors, batches, different witnesses',
          len(graphs),len(used),len(keep),len(batches),len({b for _,b,_ in batches}),flush=True)
    return batches, keep


def emit(folder, raw):
    pages, survivors = [], []
    for lim,expected in [(79,12170),(80,47431)]:
        graphs = sorted(tuple(map(int,line.split())) for line in (raw / str(lim)).read_text().splitlines())
        assert len(graphs)==len(set(graphs))==expected
        assert all((sum(map(int.bit_count,g))==104 if lim==80 else sum(map(int.bit_count,g))<=102)
                   and p.triangle_free(g) for g in graphs)
        print(lim,'sorted outsiders SHA-256',sha256(
            ''.join(' '.join(map(str,g))+'\n' for g in graphs).encode()).hexdigest())
        batches, keep = witnesses(graphs,lim)
        survivors.extend(keep)
        groups, cost = [[]], 0
        for item in batches:
            if cost >= 3500:
                groups.append([])
                cost = 0
            groups[-1].append(item)
            cost += len(item[2])+14
        for group in groups:
            k = len(pages)
            name = f'RamseyJoined{k:02d}C115'
            pages.append(name)
            data = ',\n  '.join(f'⟨{pts},0x{b:x},[\n    '+
                               ',\n    '.join(f'0x{m:x}' for m in codes)+']⟩'
                               for pts,b,codes in group)
            with (folder/(name+'.lean')).open('x') as out:
                print(f'''import MathProofs.Erdos151.RamseyJoin115
namespace Erdos151.Join115
set_option maxHeartbeats 24000000
set_option maxRecDepth 16384
def part{k} : List Batch :=
  [{data}]
theorem verify{k} : part{k}.all Batch.check = true := by decide +kernel
end Erdos151.Join115''',file=out)
    with (folder/'RamseyJoined115.lean').open('x') as out:
        for name in pages:
            print('import MathProofs.Erdos151.'+name,file=out)
        print('''import MathProofs.Erdos151.RamseyPocket115
open Finset
namespace Erdos151.Join115
open Contact109 Pocket115
set_option maxHeartbeats 24000000
set_option maxRecDepth 16384
def survivors : List Survivor :=
  [''' + ',\n   '.join(f'⟨0x{m:x},{k},{order}⟩' for m,k,order in survivors)+']',file=out)
        print('def batches := '+' ++ '.join(f'part{i}' for i in range(len(pages))),file=out)
        print('''theorem rejects : batches.all Batch.check = true := by
  simp only [batches,List.all_append,Bool.and_self,'''+
              ','.join(f'verify{i}' for i in range(len(pages)))+''']

theorem accepted : survivors.all Survivor.check = true := by decide +kernel

noncomputable section
open scoped Classical

def Cover : Prop :=
  ∀ {V : Type} {G : SimpleGraph V} {S C P : Finset V}, Cut G S C P → mass G S ≤ 160 →
    Restrictions G S C P → ∃ g ∈ pool batches survivors, ∃ f, Matrix G S g f

theorem through (cover : Cover) : Pocket115.Cover := by
  intro V G S C P cut m cond
  obtain ⟨g,i,f,r⟩ := cover cut m cond
  exact resolve rejects accepted cut.thin cut.size i r

end
end Erdos151.Join115''',file=out)
    print('negative pages, positive permutations',len(pages),len(survivors))


if __name__=='__main__':
    if not __debug__ or len(sys.argv)!=2 or not Path(sys.argv[1]).is_absolute():
        raise SystemExit('usage: python3 -IB joins115.py /new/private/folder')
    output = Path(sys.argv[1])
    output.mkdir(mode=0o700)
    generate(output)
    emit(output,output)
