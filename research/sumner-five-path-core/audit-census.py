from math import comb
for n, target in ((21,6294284),(22,9836948)):
    L=n-5
    free=comb(L+9,9)-2*comb(L+7,7)+comb(L+5,5)
    # Endpoint-pair support is nonempty; choose m leaves across the four
    # endpoint/middle-pair bundle counts, then split L-2m at the centre.
    reflection=sum((comb(m+3,3)-(m+1))*(L-2*m+1) for m in range(1,L//2+1))
    # Reflect-and-reverse exchanges signs within each outer pair and forces
    # equal center counts. All five reflected bundle values have even weight.
    both=0 if L%2 else comb(L//2+4,4)-comb(L//2+2,2)
    # Reflection and reflected reversal each fix 4 of the 16 core words;
    # reversal alone fixes none. Divide their sum by the group order 4.
    assert 4*free+reflection+both==target
    print(n,free,reflection,both,target)
