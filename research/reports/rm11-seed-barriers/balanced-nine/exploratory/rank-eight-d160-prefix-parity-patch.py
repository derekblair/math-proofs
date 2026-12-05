#!/usr/bin/env python3
"""Integrate the necessary opposite parity constraints into the joint DFS (p=0)."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
needle="  auto rec=[&](auto&& self,U in,U avail)->bool{"
code=r'''
  // Project onto the six-cube and build Mobius masks once for this loss.
  const int pivot=bit_floor(unsigned(radical));
  auto proj=[&](int x){return (x&(pivot-1))|((x>>1)&-pivot);};
  U eta=0,odd=0;
  array<int,64> yc{};
  array<U,64> face{},plus{},suffix{};
  array<int,64> target{},fixedRhs{};
  for(int i=0;i<64;i++){
   const int y=ys[i],r=proj(y);
   yc[i]=r;
   if((((6-cuts[i].root+2*loss)/4)&1)^((loss&1)&&(outphase[y]<0)))eta|=U(1)<<r;
  }
  for(int x=0;x<128;x++)
   if(W[x]&&(!a[x]||find(X.begin(),X.end(),x)!=X.end()))odd|=U(1)<<proj(x);
  for(unsigned t=0;t<64;t++){
   const int deg=popcount(t);
   if(deg<2)continue;
   for(unsigned u=0;u<64;u++){
    if((u&t)==u){
     face[t]|=U(1)<<u;
     if(!(popcount(t^u)&1))plus[t]|=U(1)<<u;
    }
    if((u&t)==t)suffix[t]|=U(1)<<u;
   }
   target[t]=((deg&1)?-1:1)*(1<<(deg-2))*pc(odd&suffix[t]);
  }
  auto mob=[&](U z,int t){return 2*pc(z&plus[t])-pc(z&face[t]);};
  if(!p){
   for(unsigned t=0;t<64;t++)if(popcount(t)>=2){
    const int g=mob(eta,t)-target[t];
    if(g&1)return false;
    if(popcount(t)>=4)fixedRhs[t]=(g/2)&1;
   }
  }
  auto linearOK=[&](U free,U parity,bool full){
   array<U,64> basis{};
   array<int,64> rhs{};
   for(unsigned t=0;t<64;t++){
    const int deg=popcount(t);
    if(deg<(full?3:4))continue;
    int b=fixedRhs[t];
    if(full){
     const int g=mob(parity,t)-target[t];
     if(g&1)return false;
     b=(g/2)&1;
    }
    U row=face[t]&free;
    while(row){
     const int j=tz(row);
     if(!basis[j]){basis[j]=row;rhs[j]=b;break;}
     row^=basis[j];b^=rhs[j];
    }
    if(!row&&b)return false;
   }
   return true;
  };
'''
assert s.count(needle)==1
s=s.replace(needle,code+needle)
s=s.replace('bitset<129> occ;occ.set(0);','bitset<129> occ;occ.set(0);\n     U allowedOrientation=0,actualParity=0;int bi=0;')
s=s.replace('      js+=(6-mu)/4;','''      const U pos=U(1)<<yc[bi++];
      js+=(6-mu)/4;
      if(mu!=6&&mu!=-18)allowedOrientation|=pos;
      if(((6-mu)/4)&1)actualParity|=pos;''')
s=s.replace('return hi>=m&&enHi>=hTarget&&js==J&&occ.test(m);',
'''return hi>=m&&enHi>=hTarget&&js==J&&occ.test(m)&&
            (p||linearOK(allowedOrientation,actualParity,true));''')
s=s.replace('array<uint32_t,64> masks{};int ci=0;','array<uint32_t,64> masks{};int ci=0; U possibleOrientation=0;')
s=s.replace('      minimum=min(minimum,v);maximum=max(maximum,v);',
'''      if(mu!=6&&mu!=-18)possibleOrientation|=U(1)<<yc[ci-1];
      minimum=min(minimum,v);maximum=max(maximum,v);''')
s=s.replace('    if(!moment)return false;', '''    if(!moment)return false;
    if(!p&&pc(possibleOrientation)<=46&&!linearOK(possibleOrientation,0,false))return false;''')
assert s.count('linearOK(')==2 and s.count('allowedOrientation')==3 and s.count('possibleOrientation')==4
print(s,end="")
