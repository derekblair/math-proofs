#!/usr/bin/env python3
"""Exact partial two-moment reachability for small ambiguous domains."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
a="int ambientMinimum=0;"
assert s.count(a)==1
s=s.replace(a,a+"\nbool exactMeanMoments=false;")
a="    if(!moment)return false;"
assert s.count(a)==1
s=s.replace(a,a+r'''
    if(exactMeanMoments&&left<=18){
     array<unsigned,64> jdomain{};
     int ambiguous=0,minJ=0,minSquare=0;
     for(int i=0;i<64;i++){
      for(uint32_t v=masks[i];v;v&=v-1){
       const int j=(6-(cuts[i].root-2*loss+4*countr_zero(v)))/4;
       jdomain[i]|=1u<<j;
      }
      const int j=countr_zero(jdomain[i]);
      minJ+=j;minSquare+=j*j;
      ambiguous+=popcount(jdomain[i])>1;
     }
     const int wantJ=J-minJ;
     if(ambiguous<=12){
      if(wantJ<0||wantJ>72)return false;
      array<bitset<433>,73> reach{};reach[0].set(0);
      int top=0;
      for(unsigned domain:jdomain){
       if(popcount(domain)<=1)continue;
       const int base=countr_zero(domain),hi=31-countl_zero(domain);
       array<bitset<433>,73> next{};
       for(int j=0;j<=top;j++)if(reach[j].any()){
        for(unsigned v=domain;v;v&=v-1){
         const int t=countr_zero(v),out=j+t-base;
         if(out<=wantJ)next[out]|=reach[j]<<(t*t-base*base);
        }
       }
       reach=next;top=min(wantJ,top+hi-base);
      }
      bool possible=false;
      for(int c=corrMin;c<=corrMax;c++){
       const int E=rootMeanEnergy+256*c;
       const int n=E-36*64+48*J;
       if(n%16)continue;
       const int goal=n/16-minSquare;
       if(goal>=0&&goal<=432&&reach[wantJ].test(goal)){possible=true;break;}
      }
      if(!possible)return false;
     }
    }
''')
a=' ambientMinimum=env("R7_AMBIENT_MINIMUM",0);'
assert s.count(a)==1
s=s.replace(a,a+'\n exactMeanMoments=getenv("R7_EXACT_MEAN_MOMENTS")!=nullptr;')
sys.stdout.write(s)
