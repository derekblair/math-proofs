# gen43 certificate generator, prototype (native, Neon review pending): labelling tree for K4D10C.Check43b recL with
# cheap leaf reasons (cap / r2: an uncovered C[Q]-edge with both ends singleton-bad) and 'full' fallback (kernel wcheck).
import sys, json
from ctx import Ctx
def tree(c, rest, asg, st):
    if not rest:
        if c.wcheck(asg): raise Exception('OPEN labelling %s' % asg)
        r = c.cheap(asg)
        st['leaf'] += 1
        if r is None: st['full'] += 1; return ('full',)
        return r
    a = rest[0]; ch = []
    for la in range(16):
        if c.cond(a, la, asg):
            st['node'] += 1
            ch.append(tree(c, rest[1:], [(a, la)] + asg, st))
        else: ch.append(('skip',))
    while ch and ch[-1] == ('skip',): ch.pop()
    return ('node', ch)
def size(t): return 1 + (sum(size(x) for x in t[1]) if t[0] == 'node' else 0)
def lean(t):
    k = t[0]
    if k == 'skip': return '.skip'
    if k == 'full': return '.full'
    if k == 'cap': return '(.cap %d)' % t[1]
    if k == 'r2': return '(.r2 %d %d %d)' % t[1:]
    return '(.node [%s])' % ', '.join(lean(x) for x in t[1])
if __name__ == '__main__':
    q = int(sys.argv[1]); cq = json.loads(sys.argv[2]); F = json.loads(sys.argv[3]); m = json.loads(sys.argv[4])
    c = Ctx(q, [tuple(e) for e in cq], [tuple(e) for e in F], m)
    st = {'node': 0, 'leaf': 0, 'full': 0}
    t = tree(c, c.order(), [], st)
    print(st, 'order', c.order(), 'size', size(t))
