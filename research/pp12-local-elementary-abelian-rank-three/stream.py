from catalog import *
def scan(path):
    _,C=all_shapes()
    gg=[labels(S)[2]for S in C]
    for row in open(path):
        lab,*items=map(int,row.split())
        a=next(g for g in gg[lab]if g[0]==1)
        b=next(g for g in gg[lab]if g[0]==2)
        C=[tuple(zip(items[k:k+12:2],items[k+1:k+12:2]))for k in range(0,132,12)]
        assert sorted(C)==sorted(transform(M,a)for M in C)==sorted(transform(M,b)for M in C)
        print(lab,*a,*b,*items)
if __name__=='__main__':scan(sys.argv[1])
