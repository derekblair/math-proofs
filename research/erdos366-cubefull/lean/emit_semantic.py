#!/usr/bin/env python3
"""Replay exact 0.247 certificates with complete orientation metadata.

Usage: python emit_semantic.py certificate.py certificate247.json OUT_DIR
Both inputs are the original subquarter proof's public source artifacts.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import product
from math import lcm
from pathlib import Path
import sys

from emit_tree import Replay, Choice, Leaf, Cut, row_int, row_lean, BATCH


class Tagged(Replay):
    def choose(self, q, ranges, options):
        node = Choice(options)
        node.q = q
        node.ranges = ranges
        return node

    def recurse(self, base, ranges, depth=0):
        assert depth <= 27
        self.calls += 1
        context = base + self.bounds(ranges)
        direct = self.lookup(context)
        if direct is not None:
            return direct
        opts4 = self.opts(4, self.h_upper(self.b, ranges[0], ranges[1]))
        opts5 = self.opts(5, self.h_upper(self.c, ranges[0], ranges[2]))
        p4 = [(r, self.lookup(context + (r,))) for r in opts4]
        R4 = [r for r, k in p4 if k is None]
        if not R4:
            return self.choose(4, ranges, [((row_int(r),), k) for r, k in p4])
        p5 = [(r, self.lookup(context + (r,))) for r in opts5]
        R5 = [r for r, k in p5 if k is None]
        if not R5:
            return self.choose(5, ranges, [((row_int(r),), k) for r, k in p5])
        done = {}
        for i, j in product(R4, R5):
            pair = self.lookup(context + (i, j))
            if pair is None:
                break
            done[i, j] = pair
        else:
            def for4(i):
                return self.choose(5, ranges, [((row_int(j),),
                    cert if cert is not None else done[i, j]) for j, cert in p5])
            return self.choose(4, ranges, [((row_int(i),),
                cert if cert is not None else for4(i)) for i, cert in p4])
        k = max(range(3), key=lambda i: ranges[i][1] - ranges[i][0])
        lo, hi = ranges[k]
        b = (lo + hi) / 2
        c = row_int(self.sub((self.a, self.b, self.c)[k], self.C(b)))
        return Cut(c, *(self.recurse(base, ranges[:k] + (child,) + ranges[k+1:], depth+1)
                        for child in ((lo, b), (b, hi))))

    def annotated(self, tree, path, counts, indent=2):
        if isinstance(tree, Leaf):
            assert set(self.witness_rows[tree.index]) <= set(path)
            b, k = divmod(tree.index, BATCH)
            return f'.leaf ((IntBatch{b:03d}.payload[{k}]?).getD [])'
        sp = ' ' * indent
        if isinstance(tree, Cut):
            return ('.cut ' + row_lean(tree.r) + '\n' + sp
                    + '(' + self.annotated(tree.lo, (tree.r,) + path, counts, indent+2) + ')\n' + sp
                    + '(' + self.annotated(tree.hi, (tuple(-x for x in tree.r),) + path,
                                           counts, indent+2) + ')')
        assert isinstance(tree, Choice)
        q = tree.q
        G = (self.b, self.c)[q-4]
        A = self.a
        a_bounds, g_bounds = tree.ranges[0], tree.ranges[q-3]
        aL, aH = a_bounds
        gL, gH = g_bounds
        second = aH - aL < gH - gL
        a, g = (aH, gL) if second else (aL, gH)
        ra = self.sub(A, self.C(a)) if second else self.ge(A, a)
        rg = self.ge(G, g) if second else self.sub(G, self.C(g))
        dA, dG = [lcm(*(x.denominator for x in r)) for r in (ra, rg)]
        iA, iG = row_int(ra), row_int(rg)
        assert iA in path and iG in path
        assert tuple(x*dA for x in ra) == iA and tuple(x*dG for x in rg) == iG
        plane = self.h_upper(G, a_bounds, g_bounds)
        assert plane == self.mul(F(9,8), self.add(self.mul(a,G),self.mul(g,A),self.C(-a*g)))
        expected = self.opts(q, plane)
        assert len(tree.options) == len(expected) == len(TAGS)
        lines = []
        for ((row,), sub), tag, rational in zip(tree.options, TAGS, expected, strict=True):
            d = lcm(*(x.denominator for x in rational))
            assert row == tuple(x*d for x in rational)
            lines.append(sp + f'({tag}, {row_lean(row)}, {d}, '
                + self.annotated(sub, (row,) + path, counts, indent+2) + ')')
        counts['choices'] += 1
        counts['entries'] += len(lines)
        return (f'.choose {literal(q==5)} ⟨{literal(second)}, {rat(a)}, {rat(g)}, '
                + f'{row_lean(iA)}, {row_lean(iG)}, {dA}, {dG}⟩ [\n'
                + ',\n'.join(lines) + '\n' + sp[:-2] + ']')


TAGS = ([f'.left {i}' for i in range(3)] + [f'.right {i}' for i in range(3)] +
        [f'.cross {i} {j}' for i,j in product(range(3),repeat=2)])


def literal(x):
    return 'true' if x else 'false'


def rat(x):
    return f'({x.numerator}/{x.denominator})' if x.denominator != 1 else str(x.numerator)


def main():
    p = ArgumentParser()
    p.add_argument('verifier', type=Path)
    p.add_argument('transcript', type=Path)
    p.add_argument('out', type=Path)
    a = p.parse_args()
    source = a.verifier.read_text().split("if __name__=='__main__':", 1)[0]
    old = sys.argv
    try:
        sys.argv = [str(a.verifier), '--read', str(a.transcript)]
        ctx = {'__name__': '_semantic_emit'}
        exec(compile(source, str(a.verifier), 'exec'), ctx)
    finally:
        sys.argv = old
    r = Tagged(ctx)
    a.out.mkdir(parents=True, exist_ok=True)
    for k, (iden, path, tree, depth, used) in enumerate(r.roots()):
        root = f'IntCover{k:02d}'
        name = f'SemanticRoot{k:02d}'
        counts = {'choices': 0, 'entries': 0}
        annotated = r.annotated(tree, path, counts)
        (a.out / (name + '.lean')).write_text(f'''import Mathproofs.Cubefull.SemanticTree
import Mathproofs.Cubefull.{root}

namespace CubefullSearch.IntBox.{name}

open RealFixture

def cost4 : CostSpec := ⟨c,a,a1,a2,b,b1,b2,3/14,4/14,247/1000⟩
def cost5 : CostSpec := ⟨b,a,a1,a2,c,⟨0,0,1,0,0,0,0⟩,
  ⟨0,0,0,0,0,1,0⟩,3/16,5/16,247/1000⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
def payload : SemanticTree :=
  {annotated}

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem checked : payload.check cost4 cost5 {depth} {root}.rootRows = true := by decide +kernel

theorem no_two_failed (x : Fin 6 → ℚ) (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (hp : holds {root}.rootRows x)
    (bad₄ : cost4.failed x) (bad₅ : cost5.failed x) : False :=
  SemanticTree.sound cost4 cost5 (by norm_num [CostSpec.valid,cost4])
    (by norm_num [CostSpec.valid,cost5]) x hx bad₄ bad₅ {depth} payload
    {root}.rootRows checked hp

end CubefullSearch.IntBox.{name}

#print axioms CubefullSearch.IntBox.{name}.no_two_failed
''')
        print(name, iden, depth, counts)


if __name__ == '__main__':
    main()
