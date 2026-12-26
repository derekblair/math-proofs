#!/usr/bin/env python3
"""Rank-preserving nine-correction search in a 4- or 5-dimensional support flat."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
def one(a,b):
 global s
 assert s.count(a)==1,a
 s=s.replace(a,b)
one('int projectedRankMode=0, rankSixNormal=0;',r'''
int projectedRankMode=0, rankSixNormal=0, lowRank=0, lowFlatIndex=-1;
U activeLowSupport=0;
long long lowSupportLanes=0, lowSupportPhaseReject=0;''')
one('void result(U in){',r'''
U xorPermute(U s,int d);
vector<U> allLowSupports(const vector<int>& X){
 assert(lowRank==4||lowRank==5);
 U base=1;
 for(int x:X){const int d=x^X.front();base|=xorPermute(base,d);}
 for(int d:requiredDoublePairs)base|=xorPermute(base,d);
 const int need=1<<lowRank;
 if(pc(base)>need)return {};
 vector<U> B={base};
 for(int n=pc(base);n<need;n*=2){
  set<U> next;
  for(U Q:B)for(int d=1;d<128;d++)if(!(Q>>d&1))next.insert(Q|xorPermute(Q,d));
  B.assign(next.begin(),next.end());
 }
 return B;
}
void result(U in){''')
one('   if(meanScreen(sigma,q,C,up,p,smallpaired)){',r'''
   auto fits=[&](){
    if(!lowRank)return meanScreen(sigma,q,C,up,p,smallpaired);
    assert(!p&&C.size()==size_t(k));
    const auto flats=allLowSupports(C);
    if(flats.empty()){++lowSupportPhaseReject;return false;}
    for(int j=0;j<int(flats.size());j++){
     if(lowFlatIndex>=0&&j!=lowFlatIndex)continue;
     activeLowSupport=flats[j];++lowSupportLanes;
     if(meanScreen(sigma,q,C,up,p,smallpaired))return true;
    }
    return false;
   };
   if(fits()){''')
one(' if(rankSixNormal){\n   assert(!p&&X.size()==4',r'''
 if(lowRank){
  assert(!p&&X.size()==size_t(k)&&activeLowSupport);
  for(int x:X)assert(activeLowSupport>>(x^X[0])&1);
  erase_if(P,[&](int x){return !(activeLowSupport>>(x^X[0])&1);});
  if(P.size()<size_t(TOTAL-k)){++circuitPrune;return false;}
 }
 if(rankSixNormal){
   assert(!p&&X.size()==4''')
one('  vector<pair<U,int>> occupancyCuts;',r'''
  array<unsigned char,128> possiblePairCount{};
  if(lowRank){
    vector<int> allowed=X;
    allowed.insert(allowed.end(),P.begin(),P.end());
    for(int x:allowed)for(int y:allowed)if(x<y)++possiblePairCount[x^y];
  }
  vector<pair<U,int>> occupancyCuts;''')
one('   int bound=localMinimum-a;',r'''
   if(lowRank&&possiblePairCount[d]<2)localMinimum=max(localMinimum,12);
   int bound=localMinimum-a;''')
one('  if(rankSixNormal)for(int x:X)rankSixKnown|=U(1)<<x;',r'''
  const int supportRank=lowRank?lowRank:6, ordinaryQuota=TOTAL-k;
  if(rankSixNormal||lowRank)for(int x:X)rankSixKnown|=U(1)<<x;''')
one('   return affineRankProjected(pts)>=6;',r'''
   return affineRankProjected(pts)>=supportRank;''')
one('  if(rankSixNormal)for(int d=1;d<128;d++){','  if(rankSixNormal||lowRank)for(int d=1;d<128;d++){')
one('   if(chi(radical,d)<0||chi(rankSixNormal,d)<0)continue;',r'''
   if(chi(radical,d)<0||(rankSixNormal&&chi(rankSixNormal,d)<0)||(lowRank&&possiblePairCount[d]<2))continue;''')
one('   if(!rankSixNormal||pc(in&ordinarySites)!=5)return true;',
    '   if((!rankSixNormal&&!lowRank)||pc(in&ordinarySites)!=ordinaryQuota)return true;')
one('    if(rankSixNormal){\n     if(5-corr<0||5-corr>need||5-corr>pc(avail&ordinarySites)\n        ||need-(5-corr)>pc(avail&~ordinarySites))return false;',
    '''    if(rankSixNormal||lowRank){
     if(ordinaryQuota-corr<0||ordinaryQuota-corr>need||ordinaryQuota-corr>pc(avail&ordinarySites)
        ||need-(ordinaryQuota-corr)>pc(avail&~ordinarySites))return false;''')
one('     const int slots=5-corr, rev=need-slots;','     const int slots=ordinaryQuota-corr, rev=need-slots;')
one('    if(projectedRankMode==7||rankSixNormal){corrMin=max(corrMin,5);corrMax=min(corrMax,5);}',
    '    if(projectedRankMode==7||rankSixNormal||lowRank){corrMin=max(corrMin,ordinaryQuota);corrMax=min(corrMax,ordinaryQuota);}')
one('  if(onlyPlaneBudget||filterPlaneKeys||rankSixNormal){','  if(onlyPlaneBudget||filterPlaneKeys||rankSixNormal){')
one(' rankSixNormal=env("R9_PRESERVING_RANK_SIX_NORMAL",0);',r'''
 rankSixNormal=env("R9_PRESERVING_RANK_SIX_NORMAL",0);
 lowRank=env("R9_PRESERVING_LOW_RANK",0);
 lowFlatIndex=env("R9_LOW_FLAT_INDEX",-1);
 assert(!lowRank||((lowRank==4||lowRank==5)&&!rankSixNormal&&!projectedRankMode&&!originalRankSeven));
 assert(lowFlatIndex>=-1&&(lowFlatIndex<0||lowRank));''')
one(' if(correctionsFirst||fullLinkedParity)assert(projectedRankMode==7||rankSixNormal);',
    ' if(correctionsFirst||fullLinkedParity)assert(projectedRankMode==7||rankSixNormal||lowRank);')
one(' if(needOriginalCircuit)assert(TOTAL==9&&SIZ==12&&cap==0);',
    ' if(needOriginalCircuit||lowRank)assert(TOTAL==9&&SIZ==12&&cap==0);')
one(' if(originalRankSeven||rankSixNormal)assert(projectTwoPairs);',' if(originalRankSeven||rankSixNormal||lowRank)assert(projectTwoPairs);')
one('cap==0&&(k>=7||originalRankSeven||rankSixNormal)','cap==0&&(k>=7||originalRankSeven||rankSixNormal||lowRank)')
one(' if(needOriginalCircuit||rankSixNormal)printf("circuit-prune=%lld rank-six-normal=%d\\n",circuitPrune,rankSixNormal);',r'''
 if(needOriginalCircuit||rankSixNormal||lowRank)printf("circuit-prune=%lld rank-six-normal=%d\n",circuitPrune,rankSixNormal);
 if(lowRank)printf("low-rank=%d support-lanes=%lld phase-reject=%lld flat-index=%d\n",lowRank,lowSupportLanes,
     lowSupportPhaseReject,lowFlatIndex);''')
one('assert((projectedRankMode==7||rankSixNormal)&&p==0&&X.size()==4);',
    'assert((projectedRankMode==7||rankSixNormal||lowRank)&&p==0&&X.size()==4);')
one('if(onlyPlaneBudget||filterPlaneKeys)assert(projectedRankMode==7||rankSixNormal);',
    'if(onlyPlaneBudget||filterPlaneKeys)assert(projectedRankMode==7||rankSixNormal||lowRank);')
print(s,end='')
