"""Generate binary covers for the 33 pocket tables and two exceptions.

The checker reads the graphs from the original Lean lists. Its input here
consists only of branch decisions and the new weights for the two exceptions.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import exceptions114
import pocket113


def plan(g, b, ps):
    def visit(u):
        if pocket113.price(u, ps) >= b:
            return 'leaf', 1, 0
        i = max(range(len(g)), key=lambda j: (g[j] & u).bit_count() if u >> j & 1 else 0)
        assert u >> i & 1 and u & g[i]
        a, n, d = visit(u ^ (1 << i))
        c, m, e = visit(u & ~g[i])
        return f'(fork {i} {a} {c})', n + m, max(d, e) + 1

    return visit((1 << len(g)) - 1)


def save(folder, name, deps, body):
    with (folder / f'Ramsey{name}114.lean').open('x') as f:
        for mod in deps:
            print('import MathProofs.Erdos151.Ramsey' + mod, file=f)
        print('''
namespace Erdos151.PriceTree114
open _root_.Erdos151.PriceTree114.Tree ActiveCuts.RowMasks PocketPrices110

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000
''', file=f)
        print(body, file=f)
        print('end Erdos151.PriceTree114', file=f)


def family(folder, name, k, entries):
    cases, deps, sizes = [], [], []
    for i, data in enumerate(entries):
        tree, n, d = plan(*data)
        sizes.append((n, d))
        item = f'{name}{i:02d}'
        deps.append(item + '114')
        table = 'Pocket113.entries' if k == 7 else 'exceptions'
        dep = 'PriceTree114' if k == 7 else 'Shared114'
        save(folder, item, [dep], f'''def tree{item} : Tree := {tree}

theorem pass{item} : verify {k} ({table}.getD {i} ([],0,[])) tree{item} = true :=
  by decide +kernel
''')
        cases.append(f'    · exact ⟨_,pass{item}⟩')
    body = f'''theorem all{name} (t : Entry) (m : t ∈ {table}) :
    (∀ p ∈ t.2.2, (p.1,{k}) ∈ rows t.1) ∧ ∀ z ∈ rows t.1, t.2.1 ≤ price z.1 t.2.2 := by
  have all (i : ℕ) (hi : i < {len(cases)}) :
      ∃ tree, verify {k} ({table}.getD i ([],0,[])) tree = true := by
    interval_cases i
{chr(10).join(cases)}
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨tree,ok⟩ := all i (by exact h)
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some] at ok
  exact checked ok
'''
    if k == 7:
        body += '''
theorem prices : Pocket113.Prices := allPocket

theorem contact (c : Pocket113.Cover) : PocketContactTest 258 :=
  Pocket113.contact c prices
'''
    save(folder, name + 'All', deps, body)
    return sizes


def emit(folder):
    save(folder, 'Shared', ['PriceTree114','Catalog113'], f'''def shared : List (ℕ × ℕ) :=
  {exceptions114.PRICES}

def exceptions : List Entry := Catalog113.special.map fun t => (t.1,43,shared)
''')
    return (family(folder, 'Pocket', 7, pocket113.entries()),
            family(folder, 'Special', 8, exceptions114.entries()))


if __name__ == '__main__':
    for k, stream in [(7, pocket113.entries()), (8, exceptions114.entries())]:
        sizes = [plan(*p)[1:] for p in stream]
        print(k, 'tables', len(sizes), 'leaves', sum(n for n, _ in sizes),
              'maximum depth', max(d for _, d in sizes))
