#!/usr/bin/env python3
"""Propagate the exact total of the opposite mean indices as a subset quota."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
a="int ambientMinimum=0;"
assert s.count(a)==1
s=s.replace(a,a+"\nbool weightedMeanQuota=false;")
a="  auto rec=[&](auto&& self,U in,U avail)->bool{"
assert s.count(a)==1
s=s.replace(a,r'''
  U heavy=0;
  int heavyTarget=-1;
  if(weightedMeanQuota){
   array<int,64> deg{};
   int required=-J;
   for(const auto &c:cuts){
    const int v=6-c.root+2*loss;
    assert(v%4==0);
    required+=v/4;
    for(U x=c.neg;x;x&=x-1)++deg[tz(x)];
   }
   const auto [low,high]=minmax_element(deg.begin(),deg.begin()+L.size());
   if(L.empty()){
    if(required)return false;
   }else if(*low==*high){
    if(required!=loss*(*low))return false;
   }else if(all_of(deg.begin(),deg.begin()+L.size(),[&](int w){return w==*low||w==*high;})){
    const int extra=required-loss*(*low),delta=*high-*low;
    if(extra<0||extra%delta)return false;
    heavyTarget=extra/delta;
    if(heavyTarget>loss)return false;
    for(size_t i=0;i<L.size();i++)if(deg[i]==*high)heavy|=U(1)<<i;
   }
  }
'''+a)
a="    if(need<0||need>left||corr>freeCorr)return false;"
assert s.count(a)==1
s=s.replace(a,a+r'''
    int neededHeavy=0,neededLight=0;
    if(heavyTarget>=0){
     const U useful=avail&heavy,other=avail&~heavy;
     neededHeavy=heavyTarget-pc(in&heavy);
     neededLight=need-neededHeavy;
     if(neededHeavy<0||neededHeavy>pc(useful)||neededLight<0||neededLight>pc(other))return false;
     const U force=(neededHeavy==pc(useful)?useful:0)|(neededLight==pc(other)?other:0);
     const U reject=(!neededHeavy?useful:0)|(!neededLight?other:0);
     if(force|reject){in|=force;avail&=~(force|reject);continue;}
    }
''')
a="    const int corrMin=corr+max(0,need-pc(avail&~ordinarySites));\n    const int corrMax=min(freeCorr,corr+min(need,pc(avail&ordinarySites)));"
assert s.count(a)==1
s=s.replace(a,r'''
    int corrMin=corr+max(0,need-pc(avail&~ordinarySites));
    int corrMax=min(freeCorr,corr+min(need,pc(avail&ordinarySites)));
    if(heavyTarget>=0){
     const U h=avail&heavy,l=avail&~heavy;
     corrMin=max(corrMin,corr+max(0,neededHeavy-pc(h&~ordinarySites))+max(0,neededLight-pc(l&~ordinarySites)));
     corrMax=min(corrMax,corr+min(neededHeavy,pc(h&ordinarySites))+min(neededLight,pc(l&ordinarySites)));
    }
''')
a=' ambientMinimum=env("R7_AMBIENT_MINIMUM",0);'
assert s.count(a)==1
s=s.replace(a,a+'\n weightedMeanQuota=getenv("R7_WEIGHTED_MEAN_QUOTA")!=nullptr;')
sys.stdout.write(s)
