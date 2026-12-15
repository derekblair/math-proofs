from itertools import product
out=[]
for d in (5,6,7,9,10,11):
    def bound(k): return sum(min((x-k-y)%d,(k+y-x)%d) for x,y in product((0,1),repeat=2))
    out.append(max(map(bound,range(1,d))))
assert out==[7,10,11,15,18,19]
assert sum([19]*3)//4==14
assert sum([7,19,19])//4==11
print(out,"edge-width",14,"dirty pentagon bound",11)
