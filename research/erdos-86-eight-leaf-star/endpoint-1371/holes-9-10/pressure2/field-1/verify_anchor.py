from itertools import product
def canon(x,y):
    p=x^y
    assert p.bit_count()==1
    return (-1)**((x&(p-1)).bit_count()%2)
for du,dv in product((-1,1),repeat=2):
    for anomaly in (1,5):
        dvect={0:du,3:dv,5:anomaly-3}
        possible=[]
        for f3,f5 in product((-1,1),repeat=2):
            spins={0:1,3:f3,5:f5}
            if all(sum(canon(h,y)*d*spins[y] for y,d in dvect.items() if (h^y).bit_count()==1)==0 for h in (1,2)):
                possible.append((f3,f5))
        assert possible==[(-du*dv,2*du//(anomaly-3))]
# The nontrivial translated swap used to orient the common fields.
def swap01(x):
    return x^(3 if ((x&1)!=0)!=((x&2)!=0) else 0)
g=lambda x: swap01(x^3)
assert all(g(x)==x for x in (1,2,5)) and g(0)==3 and g(3)==0
print('oriented pair spin identities and translated swap: verified')
