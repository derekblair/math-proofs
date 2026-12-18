from itertools import product
# Published e(3,10,m) lower bounds, Tables 4/5; no claimed new estimates.
L={35:107,36:117,37:128,38:139,39:151,40:161}
expected=[(7,6,[(0,1),(1,0)]),(534,40,[(1,1)]),
          (2163,74,[(2,2)]),(4148,108,[(3,3)])]

def profiles(m,e):
    # Independent implementation: four counters, solve for d9 and d10.
    for n5 in range(m+1):
      for n6 in range(m-n5+1):
       for n7 in range(m-n5-n6+1):
        for n8 in range(m-n5-n6-n7+1):
         z=m-n5-n6-n7-n8
         n10=2*e-5*n5-6*n6-7*n7-8*n8-9*z
         if 0<=n10<=z:yield n5,n6,n7,n8,z-n10,n10

for e,(number,slackmax,pareto) in zip(range(195,199),expected):
    P=[]
    for p in profiles(46,e):
      slack=sum(n*(e-d*d-L[45-d]) for d,n in zip(range(5,11),p))
      if slack>=0:P.append((p[4],p[3],slack))
    assert len(P)==number and max(t for _,_,t in P)==slackmax
    good={(a,b) for a,b in product(range(4),repeat=2)
          if all(a*n9+b*n8>t for n9,n8,t in P)}
    minima=sorted((a,b) for a,b in good if not any(
                    (c,d)!=(a,b) and c<=a and d<=b for c,d in good))
    assert minima==pareto
    print(e,len(P),slackmax,minima)
