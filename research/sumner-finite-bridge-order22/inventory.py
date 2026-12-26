"""Independent Euler-transform coefficient recurrence using integer arithmetic."""
def sigma_weights(n, exponents):
    return sum(j * exponents[j] for j in range(1,n+1) if n % j == 0)

def exact_quotient(x,n):
    q,r=divmod(x,n)
    assert r==0
    return q

# log-derivative of R(z)/z = product_i (1-z^i)^(-2R_i).
root=[0,1]
for n in range(1,13):
    root.append(exact_quotient(sum(sigma_weights(j,[2*x for x in root]) *
                                   root[n-j+1] for j in range(1,n+1)),n))

# Same recurrence applied to the inward-excess / outward forest product:
# n F_n = sum_{j=1}^n F_(n-j) sum_{i|j} i*(R_i+R_(i+1)).
exponents=[0]+[root[i]+root[i+1] for i in range(1,13)]
F=[1]
for n in range(1,13):
    F.append(exact_quotient(sum(F[n-j]*sigma_weights(j,exponents)
                                for j in range(1,n+1)),n))
assert F[:10]==[1,3,15,70,346,1705,8586,43504,222633,1146611]
assert sum(F[:9])==276863
assert sum(F[:10])==1423474
print(f'Stable disjoint sectors: {sum(F[:9]):,} higher-degree + {F[9]:,} exact = {sum(F[:10]):,}')

def coefficients(exponents, n):
    f=[1]
    for k in range(1,n+1):
        f.append(exact_quotient(sum(f[k-j]*sigma_weights(j,exponents)
                                   for j in range(1,k+1)),k))
    return f

s=12
I=coefficients([0]+root[2:s],s-2)
O=coefficients(root,s-2)
shards={t:I[s-1-t]*O[t-1] for t in range(1,s)}
assert shards[1]==3366058
assert sum(shards.values())==F[s-2]==5942178
print('n=22, d=10 raw normalized record inventory by outward forest order:', shards)
print('Combined strict plus disjoint higher-degree:', sum(shards.values())+1423474)
assert sum(shards.values())-3==5942175
assert sum(shards.values())-3+1423474==7365649
print('Corrected (mixed star and two tied-sign duplicates):',sum(shards.values())-3)
