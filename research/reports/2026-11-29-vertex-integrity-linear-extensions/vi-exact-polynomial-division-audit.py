"""Exact toy/specialized recurrence audit. No operator generator is claimed."""
from math import comb, factorial

def clean(p):return {j:v for j,v in p.items() if v}

def mul(p,q):
    out={}
    for i,a in p.items():
        for j,b in q.items():out[i+j]=out.get(i+j,0)+a*b
    return clean(out)

def exact_div(p,q):
    """Primitive Z[z] long division, raising on nonexact data."""
    assert q
    q_h=max(q); q_c=q[q_h]
    p=p.copy();out={}; peak=0
    for p_h in range(max(p,default=-1),q_h-1,-1):
        if p_h not in p:continue
        a,r=divmod(p[p_h],q_c)
        assert not r
        d=p_h-q_h
        out[d]=a
        for i,x in q.items():
            k=i+d
            p[k]=p.get(k,0)-a*x
            peak=max(peak,abs(p[k]).bit_length())
            if not p[k]:del p[k]
    assert not p
    return out,peak

def evalat(p,z): return sum(a*z**k for k,a in p.items())

def go():
    divisions=0
    observed_peak=0
    for n in [1,2,3,7,17,40,70]:
        # Toy form: (1+u*y)^b1 (1+u*y)^b2, each cube moment 1/(j+1).
        # c_j = binom(b1+b2,j)/(j+1).
        # Multiply the valid recurrence by (j-2)*(b1-b2). It is identically
        # singular at j=2, and has extra singular points at target b1=b2.
        # The translated curve is b1=n+z, b2=n+z^2.
        M=2*n
        H=factorial(M+1)
        bs={0:2*n,1:1,2:1}
        diff={1:1,2:-1}
        numerator={0:1}
        coeffs=[]
        for j in range(min(M,2)+1):
            if j:numerator=mul(numerator,clean({**bs,0:2*n-j+1}))
            coeffs.append({k:(H//factorial(j+1))*a for k,a in numerator.items()})
        for j in range(3,M+1):
            fact={0:j-2}
            lhs=mul(mul(diff,fact),{0:j+1})
            rhs=mul(mul(mul(fact,diff),clean({**bs,0:2*n-j+1})),coeffs[-1])
            B,peak=exact_div(rhs,lhs)
            observed_peak=max(observed_peak,peak)
            assert len(B)<=2*j+1
            assert all(evalat(B,z)*(j+1) == H*comb(evalat(bs,z),j)
                       for z in [0,1,2,17])
            coeffs.append(B)
            divisions+=1
        assert sum(B.get(0,0) for B in coeffs)*(M+1)==H*(2**(M+1)-1)
    print(divisions,'nonmonic exact divisions; singular target and artificial singular index;')
    print('largest observed intermediate integer bit length',observed_peak)

if __name__=='__main__':go()
