from pathlib import Path
import json, sys

def triple(xs):
    return '(' + ', '.join(map(str, xs)) + ')'

rows = [j for s in Path(sys.argv[2]).read_text().splitlines() if 'period' in (j := json.loads(s))]
assert len(rows) == 9
lit = '[\n' + ',\n'.join('  (' + triple(r['period']) + ', [' +
    ', '.join(triple(v) for v in r['walk']) + '])' for r in rows) + '\n]'
sys.stdout.write(Path(sys.argv[1]).read_text().replace('@@ROWS@@', lit))
