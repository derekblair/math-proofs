from pathlib import Path
import json
x=json.loads(Path('QUEUE-FULL17.log').read_text().splitlines()[-1])
y=json.loads(Path('OUTWARD-REPAIR-AFTER-H8.log').read_text().splitlines()[-1])
assert (x['gain'],x['open'],x['remaining'])==(207391786,586399414,{'1+15':31813837,'16':554585577})
assert y['extra']==291330390 and y['extraByType']=={'0':238607729,'1':52722661}
assert x['open']-y['extra']==295069024
assert 554585577-y['extra']==263255187
assert 793791200-x['gain']-y['extra']==295069024
print('ACTUAL-HOST49-D18-ZERO-STRUCTURAL-295069024-PARTIAL-PASS')
