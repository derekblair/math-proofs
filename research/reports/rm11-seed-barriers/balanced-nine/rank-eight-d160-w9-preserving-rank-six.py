#!/usr/bin/env python3
"""Rank-preserving E57 at original rank six, with a pinned projected normal."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
def one(a,b):
 global s
 assert s.count(a)==1,a
 s=s.replace(a,b)
one('int projectedRankMode=0;', 'int projectedRankMode=0, rankSixNormal=0;')
one(' H(root);',r'''
 if(rankSixNormal){
   assert(!p&&X.size()==4&&(X[0]^X[1]^X[2]^X[3])==0);
   for(int x:X)assert(chi(rankSixNormal,x^X[0])==1);
   erase_if(P,[&](int x){return chi(rankSixNormal,x^X[0])==-1;});
   if(P.size()<5){++circuitPrune;return false;}
 }
 H(root);''')
one('   int bound=localMinimum-a;',r'''
   if(rankSixNormal&&chi(rankSixNormal,d)==-1)localMinimum=max(localMinimum,12);
   int bound=localMinimum-a;''')
one('  auto rec=[&](auto&& self,U in,U avail)->bool{',r'''
  U rankSixKnown=0;
  if(rankSixNormal)for(int x:X)rankSixKnown|=U(1)<<x;
  auto rankSixFeasible=[&](U but){
   U pts=rankSixKnown;
   for(U q=but&ordinarySites;q;q&=q-1)pts|=U(1)<<P[tz(q)];
   return affineRankProjected(pts)>=6;
  };
  vector<pair<int,pair<U,int>>> rankSixCuts;
  if(rankSixNormal)for(int d=1;d<128;d++){
   if(chi(radical,d)<0||chi(rankSixNormal,d)<0)continue;
   int a=0;
   for(int x:spectralSites)a+=chi(x,d)<0;
   U b=0;
   for(int i=0;i<64;i++)if(chi(ys[i],d)<0)b|=U(1)<<i;
   rankSixCuts.push_back({d,{b,12-min(a,SIZ-a)}});
  }
  auto settledRankSixGeometry=[&](U in,U one,U two,U forced){
   if(!rankSixNormal||pc(in&ordinarySites)!=5)return true;
   vector<int> q=X;
   for(U rem=in&ordinarySites;rem;rem&=rem-1)q.push_back(P[tz(rem)]);
   array<unsigned char,128> pairCount{};
   for(int x:q)for(int y:q)if(x<y)++pairCount[x^y];
   constexpr U full=(U(1)<<64)-1;
   for(auto [d,bc]:rankSixCuts)if(pairCount[d]<2){
    auto [b,bound]=bc;
    const int hi=pc(b&one)+pc(b&two),lo=pc(b&forced);
    const int hi2=pc((full^b)&one)+pc((full^b)&two),lo2=pc((full^b)&forced);
    if(hi<bound||hi2<bound||lo>m-bound||lo2>m-bound)return false;
   }
   return true;
  };
  auto rec=[&](auto&& self,U in,U avail)->bool{''')
one('    if(need<0||need>left||corr>freeCorr)return false;',r'''
    if(need<0||need>left||corr>freeCorr)return false;
    if(rankSixNormal){
     if(5-corr<0||5-corr>need||5-corr>pc(avail&ordinarySites)
        ||need-(5-corr)>pc(avail&~ordinarySites))return false;
     const U possible=need?(in|avail):in;
     if(!rankSixFeasible(possible)){++circuitPrune;return false;}
     const int slots=5-corr, rev=need-slots;
     const U own=avail&ordinarySites, other=avail&~ordinarySites;
     const U force=(slots==pc(own)?own:0)|(rev==pc(other)?other:0);
     const U forbid=(!slots?own:0)|(!rev?other:0);
     if(force||forbid){in|=force;avail&=~(force|forbid);continue;}
    }''')
one('    if(projectedRankMode==7){corrMin=max(corrMin,5);corrMax=min(corrMax,5);}',
    '    if(projectedRankMode==7||rankSixNormal){corrMin=max(corrMin,5);corrMax=min(corrMax,5);}')
one('    if(!geometryOK(gOne,gTwo,gForced))return false;',
    '    if(!geometryOK(gOne,gTwo,gForced)||!settledRankSixGeometry(in,gOne,gTwo,gForced))return false;')
a='&&geometryOK(gOne,gTwo,gForced)&&'
one(a,'&&geometryOK(gOne,gTwo,gForced)&&settledRankSixGeometry(in,gOne,gTwo,gForced)&&')
one('  if(onlyPlaneBudget||filterPlaneKeys){','  if(onlyPlaneBudget||filterPlaneKeys||rankSixNormal){')
one('    assert(projectedRankMode==7&&p==0&&X.size()==4);',r'''
    assert((projectedRankMode==7||rankSixNormal)&&p==0&&X.size()==4);
    if(rankSixNormal&&any_of(X.begin(),X.end(),[&](int x){return chi(rankSixNormal,x^X[0])<0;}))continue;''')
one('     printf("FILTERED p=0");','     printf("FILTERED p=0");')
one(' projectedRankMode=env("R9_PROJECTED_RANK_MODE",0);',r'''
 projectedRankMode=env("R9_PROJECTED_RANK_MODE",0);
 rankSixNormal=env("R9_PRESERVING_RANK_SIX_NORMAL",0);
 assert(!rankSixNormal||(rankSixNormal>0&&rankSixNormal<128&&!projectedRankMode&&!originalRankSeven));''')
one(' if(correctionsFirst||fullLinkedParity)assert(projectedRankMode==7);',
    ' if(correctionsFirst||fullLinkedParity)assert(projectedRankMode==7||rankSixNormal);')
one(' if(onlyPlaneBudget||filterPlaneKeys)assert(projectedRankMode==7);',
    ' if(onlyPlaneBudget||filterPlaneKeys)assert(projectedRankMode==7||rankSixNormal);')
one(' if(projectedRankMode){',' if(projectedRankMode||rankSixNormal){')
one(' if(originalRankSeven)assert(projectTwoPairs);',' if(originalRankSeven||rankSixNormal)assert(projectTwoPairs);')
one('cap==0&&(k>=7||originalRankSeven)','cap==0&&(k>=7||originalRankSeven||rankSixNormal)')
one(' if(needOriginalCircuit)printf("circuit-prune=%lld\\n",circuitPrune);',
    ' if(needOriginalCircuit||rankSixNormal)printf("circuit-prune=%lld rank-six-normal=%d\\n",circuitPrune,rankSixNormal);')
print(s,end='')
