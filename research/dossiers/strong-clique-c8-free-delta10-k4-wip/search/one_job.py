# run one typecp2 instance from a JSON spec on argv[1]; print one JSON line. native helper.
import json, sys, typecp2
sp=json.loads(sys.argv[1])
r=typecp2.run(sp['u'],[tuple(x) for x in sp['F']],q=sp['q'],CQ=[tuple(x) for x in sp['CQ']],D=10,target=50,
              timeout=sp.get('timeout',300),workers=sp.get("workers",4),maxconn=sp.get('maxconn',1))
print(json.dumps(r))
