count=0
min_good=None
for s in range(1,101):
    for d in range((7*s+5)//6,(7*s+5)//6+42):
        for delta in range(1,s+1):
            h=2*d-delta
            assert h>=s
            if delta==1:assert h>=d
            T=h*(delta-1)//2
            for r in {s,s+1,2*s}:
                threshold=max(s,d+s-r-delta+1)
                cost=h-threshold+1
                assert cost>=min(h-s+1,d)>0
                l=2*r+s-1+delta
                good=l-T//cost
                assert good>=2*r
                assert (r+delta-1)+threshold>=d+s
                if delta==1:assert T==0
                count+=1
                min_good=good-2*r if min_good is None else min(min_good,good-2*r)
print(f'PASS {count} normalized serial score profiles; minimum good-side surplus {min_good}')
