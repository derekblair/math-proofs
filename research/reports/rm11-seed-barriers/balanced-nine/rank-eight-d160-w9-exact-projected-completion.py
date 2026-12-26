#!/usr/bin/env python3
"""Exact completion of projected double-pair constraints, with few unknown sites."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
a="bool projectTwoPairs=false;"
assert s.count(a)==1
s=s.replace(a,a+r'''
bool exactDoubleCompletion=false;
long long noCompletion=0;
bool completeDoubles(const vector<int>& X) {
 U known=0;
 for(int x:X)known|=U(1)<<x;
 set<U> failed;
 auto recurse=[&](auto&& self,U mask)->bool {
  if(failed.contains(mask))return false;
  const int budget=TOTAL-pc(mask);
  vector<U> chosen;
  int chosenDef=0, best=INT_MAX;
  for(int d:requiredDoublePairs){
   int have=0;
   vector<U> options;
   int one=0,two=0;
   for(int a=0;a<128;a++)if(a<(a^d)){
    U add=((U(1)<<a)|(U(1)<<(a^d)))&~mask;
    int c=pc(add);
    if(!c)++have;
    else if(c<=budget){options.push_back(add);one+=c==1;two+=c==2;}
   }
   if(have>=2)continue;
   const int def=2-have;
   int ways=one+two;
   if(def==2)
    ways=(budget>=2?one*(one-1)/2:0)+(budget>=3?one*two:0)+(budget>=4?two*(two-1)/2:0);
   if(!ways){failed.insert(mask);return false;}
   if(ways<best){best=ways;chosen=move(options);chosenDef=def;}
  }
  if(!chosenDef)return true;
  sort(chosen.begin(),chosen.end(),[](U a,U b){return pc(a)<pc(b);});
  if(chosenDef==1){
   for(U a:chosen)if(self(self,mask|a))return true;
  }else{
   for(size_t i=0;i<chosen.size();i++)for(size_t j=0;j<i;j++){
    U a=chosen[i]|chosen[j];
    if(pc(a)<=budget&&self(self,mask|a))return true;
   }
  }
  failed.insert(mask);
  return false;
 };
 return recurse(recurse,known);
}
''')
# Move the function after the declaration it uses.
start=s.index("bool completeDoubles(")
stop=s.index("\n}\n",start)+3
function=s[start:stop]
s=s[:start]+s[stop:]
a="vector<int> requiredDoublePairs;"
assert s.count(a)==1
s=s.replace(a,a+"\n"+function)
a="   if(feasibleByHyperplanes()){"
assert s.count(a)==1
s=s.replace(a,r'''
   if(exactDoubleCompletion&&!completeDoubles(X)){++noCompletion;continue;}
'''+a)
a=' projectTwoPairs=getenv("R9_PROJECTED_TWO_PAIRS")!=nullptr;'
assert s.count(a)==1
s=s.replace(a,a+r'''
 exactDoubleCompletion=getenv("R9_EXACT_DOUBLE_COMPLETION")!=nullptr;
 if(exactDoubleCompletion)assert(TOTAL==9&&SIZ==12&&cap==0);
''')
a=" if(projectTwoPairs){\n  assert(TOTAL==9&&SIZ==12&&cap==0&&(k==7||k==8||k==9));"
assert s.count(a)==1
s=s.replace(a,r'''
 if(projectTwoPairs||exactDoubleCompletion){
  assert(TOTAL==9&&SIZ==12&&cap==0&&(!projectTwoPairs||k==7||k==8||k==9));''')
a=' printf("early-rejected='
assert s.count(a)==1
s=s.replace(a,' printf("exact-projected-completion-rejects=%lld\\n",noCompletion);\n'+a)
sys.stdout.write(s)
