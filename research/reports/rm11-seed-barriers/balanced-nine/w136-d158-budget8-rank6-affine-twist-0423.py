from collections import Counter
D=[x for x in range(256)if x.bit_count()%2==1 and x<128]
assert len(D)==64
W=[]
for t in range(64):
    row=tuple(sum((-1)**(((v.bit_count()//2)+(v>>i&1)+(t&v).bit_count())&1)for v in D) for i in range(8))
    assert set(map(abs,row))=={8}
    W.append(row)
hist=Counter(sum(v<0 for v in r)for r in W)
assert hist=={8:1,6:7,4:35,2:21}
print('terminal affine twist',dict(hist))
