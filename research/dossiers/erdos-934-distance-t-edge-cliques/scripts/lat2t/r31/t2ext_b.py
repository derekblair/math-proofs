# x0 = (3,4,4) with S={0,1,2}, b=0 and D(x0)=0 (no W-neighbour), y in branch 0; types incl. (2,3,3).
# Reproduces agy Lemma 2a (min demand 3 on A) when 233 is excluded; tests whether it survives with 233 allowed.
import t2ext
x0=('344',(0,1,2),{0:2,1:1,2:1},4,0)
for allowed in ({'c2','c3','c4','344'},{'c2','c3','c4','344','233'}):
    best,arg=t2ext.run(x0,0,allowed)
    print(sorted(allowed),'min demand on A:',best)
    for xs,per,F in arg[:2]: print('   ',[(x[0],x[1],[x[2][i] for i in x[1]]) for x in xs[1:]],per,F)
