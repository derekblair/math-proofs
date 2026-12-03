import gzip,json,sys
from replay_radius_six import test_bundle
support=set()
w,g=[1,1,2,2,1,29],[1,1,5]
for p in sys.argv[1:]:
    for l in (gzip.open(p,"rt") if p.endswith(".gz") else open(p)):
        K=test_bundle(json.loads(l),w,g,6)
        assert 3<=len(K)<=15
        support.add(K)
for K in sorted(support):print(len(K),*(x for e in K for x in e))
print('literal strict support clauses',len(support),file=sys.stderr)
