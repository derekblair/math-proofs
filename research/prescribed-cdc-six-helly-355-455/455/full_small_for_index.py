from count_small4 import A,minima
import sys
pal=(0,3,1,2)
def p(f):
    return sum(1<<sum(pal[(i>>(2*j))&3]<<(2*j) for j in range(3)) for i in range(64) if f>>i&1)
with open(sys.argv[2],'w') as out:
    for f,C in A.items():
        j=max((i for i,g in enumerate(minima) if f&g==g),key=lambda i:(minima[i].bit_count(),minima[i]))
        cap=''.join(str(max(c[i] for c in C)) for i in range(16))
        print(f'{p(f):016x}', j, f'{p(minima[j]):016x}',cap,file=out)
