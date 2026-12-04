#!/usr/bin/env python3
"""Strengthen opposite cell bounds from selected/forbidden opposite corrections."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
a="bool sixDoubledSparsity=false;"
assert s.count(a)==1
s=s.replace(a,a+"\nbool linkDirectionalPairs=false;\nU xorPermute(U s,int d);")
a="  vector<pair<U,int>> occupancyCuts;"
assert s.count(a)==1
s=s.replace(a,a+r'''
  struct ConditionalCut{U side;int floor,d;};
  vector<ConditionalCut> conditionalCuts;
  U centeredNonzeros=0;
  if(linkDirectionalPairs)for(int x=0;x<128;x++)if(a[x])centeredNonzeros|=U(1)<<x;
''')
a="   occupancyCuts.emplace_back(b,bound);"
assert s.count(a)==1
s=s.replace(a,a+r'''
   if(linkDirectionalPairs&&localMinimum<12)conditionalCuts.push_back({b,12-a,d});
''')
a="  auto orientationOccupancyOK=[&](U free,U parity,U even,U odd,U triple){"
assert s.count(a)==1
s=s.replace(a,r'''
  auto selectedGeometryOK=[&](U in,U avail,U one,U two,U forced){
   if(!linkDirectionalPairs||p||conditionalCuts.empty())return true;
   U known=0, eligible=centeredNonzeros;
   for(int x:X)known|=U(1)<<x;
   for(size_t i=0;i<P.size();i++){
    if(in>>i&1)known|=U(1)<<P[i];
    else if(!(avail>>i&1))eligible&=~(U(1)<<P[i]);
   }
   assert((known&~eligible)==0);
   const int budget=TOTAL-pc(known);
   if(budget<0||pc(eligible)<TOTAL)return false;
   const U F=eligible&~known;
   constexpr U full=(U(1)<<64)-1;
   for(const auto &q:conditionalCuts){
    const U side=q.side;
    const int hi=pc(side&one)+pc(side&two),lo=pc(side&forced);
    const int hi2=pc((full^side)&one)+pc((full^side)&two),lo2=pc((full^side)&forced);
    if(hi>=q.floor&&hi2>=q.floor&&lo<=m-q.floor&&lo2<=m-q.floor)continue;
    const U kn=xorPermute(known,q.d),fr=xorPermute(F,q.d);
    const int c0=pc(kn&known)/2,c1=pc(fr&known),c2=pc(fr&F)/2;
    const int cross=min(budget,c1);
    if(c0+cross+min(c2,(budget-cross)/2)<2)return false;
   }
   return true;
  };
'''+a)
a="     return hi>=m&&enHi>=hTarget&&js==J&&occ.test(m)&&geometryOK(gOne,gTwo,gForced)&&"
assert s.count(a)==1
s=s.replace(a,a+"\n            selectedGeometryOK(in,0,gOne,gTwo,gForced)&&")
a="    if(!geometryOK(gOne,gTwo,gForced))return false;"
assert s.count(a)==1
s=s.replace(a,a+r'''
    if((left<=20||(corr>0&&left%4==0))&&!selectedGeometryOK(in,avail,gOne,gTwo,gForced))return false;
''')
a=' sixDoubledSparsity=getenv("R9_SIX_DOUBLED_SPARSITY")!=nullptr;'
assert s.count(a)==1
s=s.replace(a,a+r'''
 linkDirectionalPairs=getenv("R9_LINK_DIRECTIONAL_PAIRS")!=nullptr;
 if(linkDirectionalPairs)assert(directionalMinimum);
''')
sys.stdout.write(s)
