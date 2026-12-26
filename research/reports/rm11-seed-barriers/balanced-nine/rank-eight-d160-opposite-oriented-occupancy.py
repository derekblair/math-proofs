#!/usr/bin/env python3
"""Couple exact opposite support occupancy to the mod-four Walsh lift."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
a="int ambientMinimum=0;"
assert s.count(a)==1
s=s.replace(a,a+"\nbool orientedOccupancy=false;")
a="  auto rec=[&](auto&& self,U in,U avail)->bool{"
assert s.count(a)==1
s=s.replace(a,r'''
  auto orientationOccupancyOK=[&](U free,U parity,U even,U odd,U triple){
   array<U,64> basis{};
   array<int,64> rhs{};
   U pivotMask=0;
   for(unsigned t=0;t<64;t++)if(popcount(t)>=3){
    const int g=mob(parity,t)-target[t];
    if(g&1)return false;
    int b=(g/2)&1;
    U row=face[t]&free;
    while(row){
     int j=tz(row);
     if(!basis[j]){basis[j]=row;rhs[j]=b;pivotMask|=U(1)<<j;break;}
     row^=basis[j];b^=rhs[j];
    }
    if(!row&&b)return false;
   }
   const U f=free&~pivotMask;
   if(pc(f)>12)return true; // consistent relaxed system; no rejection
   for(U sub=f;;sub=(sub-1)&f){
    U u=sub;
    for(int j=63;j>=0;j--)if(basis[j]&&((pc(basis[j]&u)&1)^rhs[j]))u|=U(1)<<j;
    U single=0;
    for(U x=even;x;x&=x-1)if(u>>yc[tz(x)]&1)single|=x&-x;
    const int base=pc(odd)+2*pc(even)-pc(single);
    const int need=m-base;
    if(need>=0&&!(need&1)&&need<=2*pc(triple)){
     const int slots=need/2;
     bool pass=true;
     for(auto [side,bound]:occupancyCuts){
      const int b=pc(odd&side)+2*pc(even&side)-pc(single&side);
      const int t=pc(triple&side);
      const int needHere=max(0,(bound-b+1)/2);
      const int needOther=max(0,(bound-(base-b)+1)/2);
      if(max({0,slots-(pc(triple)-t),needHere})>min({slots,t,slots-needOther})){
       pass=false;break;
      }
     }
     if(pass)return true;
    }
    if(!sub)break;
   }
   return false;
  };
''' + a)
a="     U allowedOrientation=0,actualParity=0;int bi=0;"
assert s.count(a)==1
s=s.replace(a,a+"\n     U evenOcc=0,oddOcc=0,tripleOcc=0;")
a="      const U geo=U(1)<<(bi-1);"
assert s.count(a)==1
s=s.replace(a,a+r'''
      if(mu==-2||mu==-10)evenOcc|=geo;
      if(mu==2||mu==-14)oddOcc|=geo;
      if(mu==-6)tripleOcc|=geo;
''')
a="(p||linearOK(allowedOrientation,actualParity,true));"
assert s.count(a)==1
s=s.replace(a,"(p||(orientedOccupancy?orientationOccupancyOK(allowedOrientation,actualParity,evenOcc,oddOcc,tripleOcc):linearOK(allowedOrientation,actualParity,true)));")
a=' ambientMinimum=env("R7_AMBIENT_MINIMUM",0);'
assert s.count(a)==1
s=s.replace(a,a+'\n orientedOccupancy=getenv("R7_ORIENTED_OCCUPANCY")!=nullptr;')
sys.stdout.write(s)
