from itertools import product

def patterns():
    for h in range(0,9,2):
        for x,y,z in product(range(9),range(9),range(3)):
            if x+y+z+h!=8:continue
            for c in range(-z,z+1,2):
                a,b=4+c,-2*c
                if abs(a)>x or abs(b)>y or (a-x)%2 or (b-y)%2:continue
                yield (h, *((n+s)//2 if j==0 else (n-s)//2 for n,s in ((x,a),(y,b),(z,c)) for j in range(2)))

PATS=tuple(patterns())
if __name__=='__main__':
    for i,p in enumerate(PATS): print(i,*p)
