from random import Random
rng=Random(379824)
cnt=[0,0,0]
for _ in range(40000):
    inside=set(rng.sample(range(128),rng.randrange(30,111)))
    k=rng.randrange(8,13)
    row=rng.sample(range(128),k)
    z,h=rng.randrange(1,128),rng.randrange(2)
    off=lambda x: ((x&z).bit_count()&1)!=h
    upper=sum(x not in inside and off(x) for x in range(128))
    outside=sum(x not in inside for x in row)
    t=rng.randrange(-4,36)
    old=upper-sum(x in inside and off(x) for x in row)>=t+4*outside
    B=upper-t-4*outside
    if B<0:
        got=False
        cnt[0]+=1
    elif B>=k-outside:
        got=True
        cnt[1]+=1
    else:
        got=True
        cnt[2]+=1
        for x in row:
            if x in inside and off(x):
                B-=1
                if B<0:
                    got=False
                    break
    assert old==got
print("terminal",sum(cnt),"reject/accept/scan",*cnt)
