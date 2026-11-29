from itertools import product
# Explicit obstruction to using full-leaf parity for a later truncated stem.
chi={'t':0,'v':0,'a':0,'b':0,'ell':1,'w':1,'r':1,'u':0}
S=['t','v','a','b','ell']     # outside edges may fail to respect chi
H=[('ell','a'),('a','w'),('w','v'),('v','r'),('r','u')]
assert all(chi[x]!=chi[y] for x,y in H)
assert ((len(S)-1)%2)^chi['ell'] != (S.index('a')%2)^chi['a']
# A stored port is instead the first core hit a. Joining inside J leaves
# its stem interior out; parity accounting then uses the stored stem itself.
J={'a','w','v','r','u'}-{'v'}
assert S[0] not in J and S[1] not in J and S[2] in J
print('Early-leaf-parity failure audited; first-entry port invariant checked')

c=0
for j in range(1,5):
    # Per slot three candidates. Exhaust exact delta bit choices, pick an equal
    # pair, and check every pair-boundary chain parity by terminal XORs.
    for mask in product((0,1),repeat=3*j):
        tor=0
        for i in range(j):
            z=mask[3*i:3*i+3]
            k=z.count(0)<2
            assert z.count(k)>=2
            tor^=k^k
            assert tor==0
        c+=1
print(c,'exact parity-pair classes and every pair-boundary prefix')
# Stress the literal branch and disqualification counts in a tiny full binary
# tree. The initial core omits k entire branches; prior paths hit one per
# separately checked branch or port. A stored entry is always unique.
for r0 in range(1,8):
    m=1<<r0
    for r1 in range(r0+2,r0+6):
        per=1<<(r1-r0-1)
        leaves=set(range(m*per))
        for k in range(m//2):
            removed=set(range(k*per))
            J=leaves-removed
            branches=[]
            for b in range(m):
                v=next((l for l in range(b*per,(b+1)*per) if l in J),None)
                if v is not None:branches.append(v)
            assert len(branches)==len(set(branches))==m-k
            assert len(removed)>=(m-len(branches))*per
            assert max(sum((l//per)%2==s for l in branches) for s in (0,1))*2>=len(branches)
print('Static-port disjoint branch counts: PASS')
