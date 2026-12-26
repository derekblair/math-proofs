from pathlib import Path
# Allow only weights 2,7,8,9 at or below the middle if 1,3,4,5,6
# have all been ruled out.  Counts correspond to directions, hence
# also to the number of distinct size-two codewords.
src=Path(__file__).with_name('rank-eight-d160-small-code-shelves.py').read_text()
exec(src.split('for n in (15,17,19):')[0])
V=solve(19,(2,7,8,9))
assert len(V)==17 and min(v[0] for v in V)==4
print('17 affine moment vectors; at least four weight-two words')
# Any two disjoint weight-two words sum to a weight-four word.
# If all weight-two supports meet, two edges force their triangle
# by addition, and no fourth distinct edge can meet all three.
from itertools import combinations
T=({0,1},{0,2},{1,2})
assert all({*x} in T for x in combinations(range(5),2) if all(set(x)&y for y in T))
print('weight-four absence permits at most three weight-two words')
