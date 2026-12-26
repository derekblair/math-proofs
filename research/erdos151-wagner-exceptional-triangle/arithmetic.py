from itertools import product,combinations
good=[]
for t in product(range(4,11),repeat=3):
    if sum(t)%3:continue
    if all((a+b)%2==0 and a+b<=10 for a,b in combinations(t,2)):good.append(t)
assert good==[(4,4,4),(5,5,5)]
pairs=list(combinations(range(4),2))
cycles=0
for code in range(1<<len(pairs)):
    e={pair for i,pair in enumerate(pairs) if (code>>i)&1}
    if min(sum(i in uv for uv in e) for i in range(4))<2:continue
    if any(all(uv in e for uv in combinations(t,2)) for t in combinations(range(4),3)):continue
    assert len(e)==4
    cycles+=1
assert cycles==3
for q in range(8,14):assert 8*q-40>q*q//3
assert 8*7-40==7*7//3==16
print("codegree triples",good,"four-cycle labellings",cycles,"Turan range 7..13")
