#!/usr/bin/env python3
"""Use the mandatory original four-circuit; optionally restrict to original rank seven."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
a='bool directionalMinimum=false;'
assert s.count(a)==1
s=s.replace(a,a+r'''
bool needOriginalCircuit=false, originalRankSeven=false;
long long circuitPrune=0;
int planeRepresentative=-1;
int affineRankProjected(U m){
 if(!m)return -1;
 const int o=tz(m);array<int,7> R{};int rank=0;
 for(;m;m&=m-1)for(int v=tz(m)^o;v;){
  const int j=31-countl_zero(unsigned(v));if(!R[j]){R[j]=v;++rank;break;}v^=R[j];
 }
 return rank;
}
vector<U> circuitPlaneMasks(U allowed,const vector<int>& cuts){
 vector<U> masks;
 if(cuts.size()>=2){
  const int a=cuts[0],b=cuts[1];
  assert(a&&b&&a!=b);
  for(int d:cuts)if(d!=a&&d!=b&&d!=(a^b))return masks;
  for(U s=allowed;s;s&=s-1){
   const int x=tz(s);
   if(x>min({x^a,x^b,x^a^b}))continue;
   const U q=(U(1)<<x)|(U(1)<<(x^a))|(U(1)<<(x^b))|(U(1)<<(x^a^b));
   if((q&allowed)==q)masks.push_back(q);
  }
  return masks;
 }
 for(U i=allowed;i;i&=i-1){
  const int x=tz(i);
  for(U j=i&(i-1);j;j&=j-1){
   const int y=tz(j);
   for(U k=j&(j-1);k;k&=k-1){
    const int z=tz(k),w=x^y^z;
    if(w<=z||!(allowed>>w&1))continue;
    if(!cuts.empty()&&cuts[0]!=(x^y)&&cuts[0]!=(x^z)&&cuts[0]!=(x^w))continue;
    masks.push_back((U(1)<<x)|(U(1)<<y)|(U(1)<<z)|(U(1)<<w));
   }
  }
 }
 return masks;
}
''')
a="   int bound=localMinimum-a;"
assert s.count(a)==1
s=s.replace(a,r'''
   if(originalRankSeven&&requiredDoublePairs.size()>=2){
    const int u=requiredDoublePairs[0],v=requiredDoublePairs[1];
    if(d!=u&&d!=v&&d!=(u^v))localMinimum=max(localMinimum,12);
   }
'''+a)
a='  auto rec=[&](auto&& self,U in,U avail)->bool{'
assert s.count(a)==1
s=s.replace(a,r'''
  vector<U> necessaryPlanes;
  U fixedCircuitSites=0;
  if(needOriginalCircuit){
   assert(!p&&X.size()==size_t(k));
   for(int x:X)fixedCircuitSites|=U(1)<<x;
   U allowed=fixedCircuitSites;
   for(int x:P)allowed|=U(1)<<x;
   necessaryPlanes=circuitPlaneMasks(allowed,originalRankSeven?requiredDoublePairs:vector<int>{});
   if(planeRepresentative>=0){
    assert(originalRankSeven&&requiredDoublePairs.size()>=2);
    erase_if(necessaryPlanes,[](U q){return tz(q)!=planeRepresentative;});
   }
   if(necessaryPlanes.empty()){++circuitPrune;return false;}
   if(originalRankSeven&&affineRankProjected(allowed)<6){++circuitPrune;return false;}
  }
  auto circuitOK=[&](U in,U avail){
   U required=fixedCircuitSites,allowed=fixedCircuitSites;
   for(size_t i=0;i<P.size();i++){
    if(in>>i&1)required|=U(1)<<P[i];
    if((in|avail)>>i&1)allowed|=U(1)<<P[i];
   }
   if(pc(required)>9||pc(allowed)<9)return false;
   if(originalRankSeven&&affineRankProjected(allowed)<6)return false;
   for(U mask:necessaryPlanes)if(!(mask&~allowed)&&pc(mask|required)<=9&&
      (!originalRankSeven||affineRankProjected(mask|required)+9-pc(mask|required)>=6))return true;
   return false;
  };
'''+a)
a='    if(need<0||need>left||corr>freeCorr)return false;'
assert s.count(a)==1
s=s.replace(a,a+r'''
    if(needOriginalCircuit&&
       (!need||need==left||!in||left<=18||left%5==0)&&
       !circuitOK(need==left?in|avail:in,(!need||need==left)?0:avail)){
      ++circuitPrune;return false;
    }
''')
a=' ambientMinimum=env("R7_AMBIENT_MINIMUM",0);'
assert s.count(a)==1
s=s.replace(a,a+r'''
 originalRankSeven=env("R9_ORIGINAL_RANK_SEVEN",0);
 planeRepresentative=env("R9_ORIGINAL_PLANE_REP",-1);
 assert(-1<=planeRepresentative&&planeRepresentative<128);
 if(planeRepresentative>=0)assert(originalRankSeven);
 needOriginalCircuit=originalRankSeven||env("R9_REQUIRE_ORIGINAL_CIRCUIT",0);
''')
a=' if(SIZ==9)ex2=0;'
assert s.count(a)==1
s=s.replace(a,a+r'''
 if(needOriginalCircuit)assert(TOTAL==9&&SIZ==12&&cap==0);
''')
a=' projectTwoPairs=getenv("R9_PROJECTED_TWO_PAIRS")!=nullptr;'
assert s.count(a)==1
s=s.replace(a,a+'\n if(originalRankSeven)assert(projectTwoPairs);')
a='  assert(TOTAL==9&&SIZ==12&&cap==0&&(k==7||k==8||k==9));'
assert s.count(a)==1
s=s.replace(a,'  assert(TOTAL==9&&SIZ==12&&cap==0&&(k>=7||originalRankSeven));')
a=' }else if(projectTwoPairs){'
assert s.count(a)==1
s=s.replace(a,' }else if(projectTwoPairs&&k>=8){')
a=' printf("early-rejected='
assert s.count(a)==1
s=s.replace(a,' if(needOriginalCircuit)printf("circuit-prune=%lld\\n",circuitPrune);\n'+a)
print(s,end='')
