from itertools import combinations,product
from odd_deficit import matrices,domain
from scout3 import D

def all_reconstruct():
    for L in range(2,40):
        for seq in combinations([x for x in range(2,L) if (x^L)&1],4):
            S=(*seq,L)
            if not any(D(x) for x in S) or not any(D(x+1) for x in S):
                continue
            if any(D(x+y+1) for x,y in combinations(S,2)):
                yield S

A=set(all_reconstruct())
B=set(domain())
assert A==B and len(A)==384
assert not any(D(x+2) for S in B for x in S)
for S in B:
    L=S[-1]
    delta=tuple(sorted(L-x for x in S[:-1]))
    values=(0,*delta)
    def admissible(m):
        a,x,z,b,y,c=m
        return (x>=a+b+2 and y>=b+c+2 and z>=max(a+y,c+x)+2
                and not ((x-a-b)|(y-b-c)|(z-a-b-c))&1)
    assert set(matrices(delta))=={m for m in product(values,repeat=6) if admissible(m)}
    for a,x,z,b,y,c in matrices(delta):
        assert a==c==0 and b>0 and b&1
print("384 arithmetic profiles; exact matrix domains and odd geometry agree")
regions=[(i,i+r) for r in range(1,5) for i in range(5-r)]
words={}
for suffix in product((0,1),repeat=4):
    word=(0,*suffix)
    def depth(is_counted):
        acc={}
        for i,j in regions:
            inner=max((depth for (a,b),depth in acc.items() if i<=a<b<=j),default=0)
            acc[i,j]=inner+is_counted(i,j)
        return acc[0,4]
    evens=depth(lambda i,j: word[i]==word[j] and j-i>=2)
    odds=depth(lambda i,j: word[i]!=word[j])
    words[word]=evens,odds
for ec in range(4):
    found=[word for word,(e,o) in words.items() if e<=ec and o<=4-ec]
    assert found == [[],[],[(0,1,0,1,0)],[(0,0,0,0,0)]][ec]
print("Five-contact parity-rank screen: 16 words, two possible patterns.")
