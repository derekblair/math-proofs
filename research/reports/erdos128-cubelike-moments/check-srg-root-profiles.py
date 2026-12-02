"""Exact rooted-profile optima for triangle-free strongly regular fixtures."""
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
from pathlib import Path
import sys
import subprocess, tempfile
from itertools import combinations
from pathlib import Path
generator=sum(1<<i for i in (0,1,5,6,7,9,11))
fixtures={}
hexads=set()
for word in range(1<<12):
    x=0
    for i in range(12):
        if word>>i&1: x^=generator<<i
    x |= (x.bit_count()%2)<<23
    if x.bit_count()==8 and x>>22==3: hexads.add(x&((1<<22)-1))
assert len(hexads)==77
assert all(sum(T&x==T for x in hexads)==1 for q in combinations(range(22),3) for T in [sum(1<<i for i in q)])
blocks=sorted(hexads)
hs=[(0,i) for i in range(1,23)]+[(p+1,j+23) for p in range(22) for j,b in enumerate(blocks) if b>>p&1]+[(i+23,j+23) for i,j in combinations(range(77),2) if blocks[i]&blocks[j]==0]
N=[set() for _ in range(100)]
for i,j in hs:N[i].add(j);N[j].add(i)
assert all(len(n)==22 for n in N)
for i,j in combinations(range(100),2):assert len(N[i]&N[j])==(0 if i in N[j] else 6)
def fixture(name,V,params):
 es=[(i,j) for i,j in combinations(range(len(V)),2) if V[i] in N[V[j]]]
 a=[set() for _ in V]
 for u,v in es:a[u].add(v);a[v].add(u)
 d,l= params
 assert all(len(s)==d for s in a)
 for i,j in combinations(range(len(V)),2):assert len(a[i]&a[j])==(0 if i in a[j] else l)
 fixtures[name]=' '.join(map(str,(len(V),len(es))))+'\n'+''.join(f'{u} {v}\n' for u,v in es)
fixture('hs',list(range(100)),(22,6))
fixture('gew',sorted(set(range(100))-(N[0]|N[1])),(10,2))
fixture('m22',sorted(set(range(100))-{0}-N[0]),(16,4))

if sys.argv[1:] == ['--emit-hs']:
    print(fixtures['hs'],end='')
    raise SystemExit(0)

CPP=r'''
#include <array>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
struct Key { array<unsigned short, 152> s{}; bool operator==(const Key &x) const { return s==x.s; } };
struct H { size_t operator()(const Key &x) const { size_t h=1; for(auto v:x.s) h=h*511+v; return h; } };
struct Val { int a,b,c,d, typ; long long count; };
int main(int argc,char** argv){
 int n,m; cin>>n>>m;
 vector<pair<int,int>> E; bool A[100][100]={}; int P[16][16];
 int mode=argc>1?atoi(argv[1]):0;
 for(int i=0,t=16;i<16;i++)for(int j=i;j<16;j++)P[i][j]=P[j][i]=t++;
 for(int k=0,u,v;k<m;k++){cin>>u>>v; A[u][v]=A[v][u]=true;E.push_back({u,v});}
 unordered_map<Key, Val, H> U;
 auto calc=[&](int a,int b,int c,int d,int typ){
  Key k; int s[100];
  for(int i=0;i<n;i++){s[i]=int(A[a][i])+2*int(A[b][i])+4*int(A[c][i])+8*int(A[d][i]); k.s[s[i]]++;}
  for(auto [i,j]:E)k.s[P[s[i]][s[j]]]++;
  auto [it,ok]=U.try_emplace(k,Val{a,b,c,d,typ,0}); it->second.count++;
 };
 if(mode==0){
  for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){
   auto [a,b]=E[i]; auto [c,d]=E[j];
   if(a==c||a==d||b==c||b==d||A[a][c]||A[a][d]||A[b][c]||A[b][d])continue;
   calc(a,b,c,d,2);
  }
 }else for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)for(int d=c+1;d<n;d++){
  int typ=A[a][b]+A[a][c]+A[a][d]+A[b][c]+A[b][d]+A[c][d];
  calc(a,b,c,d,typ);
 }
 cout<<n<<" "<<m<<" "<<U.size()<<"\n";
 for(auto& [k,v]:U){cout<<v.a<<" "<<v.b<<" "<<v.c<<" "<<v.d<<" "<<v.typ<<" "<<v.count; for(int s:k.s)cout<<" "<<s;cout<<"\n";}
}
'''

def optimum(N,E,need):
    labs=sorted(i for i,n in enumerate(N) if n)
    nonzero=labs[:]
    if 0 in nonzero: nonzero.remove(0)
    best=F(sum(E.values())); wit=None
    for x in [-1]+nonzero:
      J=[j for j in nonzero if j!=x]
      for mask in range(1<<len(J)):
        on=[j for p,j in enumerate(J) if mask>>p&1]
        k=need-sum(N[j] for j in on)
        if k<0 or k>N[0]+(N[x] if x>=0 else 0): continue
        C=sum(E[i,j] for i in on for j in on if i<=j)
        if C>=best:continue
        if x<0:
          lo=hi=F(0)
        else:
          lo=max(F(0),(k-N[0])/N[x]);hi=min(F(1),k/N[x])
        if lo>hi:continue
        d0=sum(E[0,j] for j in on)
        dx=sum(E[min(j,x),max(j,x)] for j in on) if x>=0 else 0
        e0x=E[0,x] if x>=0 else 0
        exx=E[x,x] if x>=0 else 0
        def cost(t):
          v=(k-(N[x]*t if x>=0 else 0))/N[0] if N[0] else 0
          return C+d0*v+dx*t+E[0,0]*v*v+e0x*v*t+exx*t*t
        trials=[lo,hi]
        if lo<hi:
          f,g=cost(lo),cost(hi);mid=cost((lo+hi)/2)
          A=2*(f+g-2*mid);B=g-f-A
          if A>0 and -2*A<B<0:trials.append(lo-(hi-lo)*B/(2*A))
        for t in trials:
          a=cost(t)
          if a<best:best=a;wit=(on,x,t)
    return best,wit

def binary_min(N,E):
 n=sum(N);d=[i for i in range(16) if N[i] and i>0]
 e=F(sum(E.values()))
 opt=(e/4,0,F(0))
 for idx in range(1<<len(d)):
  A={v for j,v in enumerate(d) if idx>>j&1}
  S=sum(N[i] for i in A)
  s=F(S,n);m=max(s,1-s)
  u=sum(x for (i,j),x in E.items() if i in A and j in A)
  v=sum(x for (i,j),x in E.items() if (i in A) != (j in A))
  D=2*u+v-2*s*e
  Q=u*(1-s)*(1-s)-v*(1-s)*s+(e-u-v)*s*s
  lamb=1/(2*m)
  vals=[-lamb,lamb]
  if Q>0:
   a=-D/(4*Q)
   if -lamb<a<lamb:vals.append(a)
  for t in vals:
   f=e/4+t*D/2+t*t*Q
   if f<opt[0]:opt=(f,idx,t)
 return opt

cases = {
    ('hs', 0): (154000, 1, F(220)),
    ('gew', 0): (15120, 3, F(8509,144)),
    ('m22', 0): (55440, 1, F(128)),
    ('hs', 1): (3921225, 43, F(10552,49)),
}
with tempfile.TemporaryDirectory(prefix="root-profile-") as directory:
    exe=Path(directory)/'quotients'
    source=Path(directory)/'quotients.cpp'
    source.write_text(CPP)
    subprocess.run(['c++','-std=c++17','-O3',str(source),'-o',str(exe)],check=True)
    for (name,mode),expected in cases.items():
        result=subprocess.run([str(exe),str(mode)],input=fixtures[name],text=True,stdout=subprocess.PIPE,check=True).stdout
        rs=result.splitlines()
        n,m,q=map(int,rs[0].split())
        R=[]
        binary=[]
        counted=0
        for line in rs[1:]:
            a,b,c,d,typ,count,*v=map(int,line.split())
            N=v[:16]
            E=dict(zip(((i,j) for i in range(16) for j in range(i,16)),v[16:]))
            if sum(N)!=n or sum(E.values())!=m or any(E[i,i]!=0 for i in range(1,16)):
                raise ValueError((name,mode,(a,b,c,d)))
            k,w=optimum(N,E,F(n,2))
            counted+=count
            R.append(k)
            if mode==0: binary.append(binary_min(N,E)[0])
        got=counted,q,min(R)
        if len(R)!=q or got!=expected: raise ValueError((name,mode,got,expected))
        print(name,mode,got,'normalized',min(R)/n**2,flush=True)
        if mode==0:
            expected_binary = {'hs':F(3125,14), 'gew':F(5047,81), 'm22':F(41503,320)}[name]
            if min(binary)!=expected_binary: raise ValueError((name,min(binary),expected_binary))
            print(name,'two-level exact optimum', min(binary),'; profiled',min(R),flush=True)

# Direct replay of the eight-root witness; no optimizer is required.
roots = [75,34,56,70,83,13,5,27]
accepted_masks = {0,1,7,8,9,16,17,18,19,20,21,32,40,104,128,136,160,200}
hs_neighbors = [set() for _ in range(100)]
for u,v in hs:
    hs_neighbors[u].add(v)
    hs_neighbors[v].add(u)
S = {v for v in range(100)
     if sum((v in hs_neighbors[r]) << i for i,r in enumerate(roots)) in accepted_masks}
if len(S) != 50 or sum(v in S and w in S for v,w in hs) != 196:
    raise ValueError('eight-root witness failed')
print('Eight-root witness: 50 vertices and 196 edges.')

# A fractional selector crosses 221 edges on HS where every binary selector fails.
roots=(0,1,24,29)
a=[]
for v in range(100):
    m=sum((v in hs_neighbors[root])<<j for j,root in enumerate(roots))
    a.append({0:F(1),2:F(1),1:F(2,5)}.get(m,F(0)))
if sum(a)!=50 or sum(a[u]*a[v] for u,v in hs)!=220:
    raise ValueError('fractional selector failed')
margin=(F(220,10000)-F(1100,40000))+(F(1100,10000)-F(4*221,10000))*F(101,400)
if margin != F(-23,500000): raise ValueError(margin)
print('Fractional-selector threshold margin at 221 edges:',margin)
