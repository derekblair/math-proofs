from independent import *
ps=[]
for a,b,c,d,e,f in product(range(3),repeat=6):
    det=(a*d-b*c)%3
    if det:ps.append([D.index(orient(((a*x+b*y)%3,(c*x+d*y)%3,(det*z+e*x+f*y)%3))) for x,y,z in D])
rest=set(combinations(range(13),4))
while rest:
    S=min(rest); O={tuple(sorted(p[i] for i in S)) for p in ps}; rest-=O
    print(S,len(O),len(list(trans([tuple(range(9*j,9*j+9)) for j in range(13) if j not in S]))))
