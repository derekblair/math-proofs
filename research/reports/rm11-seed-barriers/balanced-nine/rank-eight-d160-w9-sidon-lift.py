#!/usr/bin/env python3
"""Add the exact Sidon lift test for the projected nine-flip branch."""
import sys
p = sys.stdin.read()
key = "bool projectTwoPairs=false;"
assert p.count(key) == 1
p = p.replace(key, key + r'''
bool originalSidon=false;
long long sidonReject=0;
bool hasSidonLift(const vector<int>& x) {
  int first[128]={}, basis[9]={};
  bool twice[128]={};
  for(int i=0;i<int(x.size());i++)for(int j=0;j<i;j++){
    const int d=x[i]^x[j], pair=(1<<i)^(1<<j);
    assert(d);
    if(twice[d])return false;
    if(!first[d]){first[d]=pair;continue;}
    twice[d]=true;
    // Bit 9 stores the inhomogeneous right hand side (one).
    int equation=first[d]^pair^(1<<9);
    for(int b=8;b>=0;b--)if(equation>>b&1){
      if(basis[b])equation^=basis[b];
      else{basis[b]=equation;equation=0;break;}
    }
    if(equation)return false;
  }
  return true;
}
''')
key = " if(checkXor!=xr)return;"
assert p.count(key)==1
p = p.replace(key,key+r'''
 if(originalSidon){
   if(!hasSidonLift(X)){++sidonReject;return;}
   if(k==8){
     bool possible=false;
     for(int y=0;y<128;y++)if(find(X.begin(),X.end(),y)==X.end()){
       X.push_back(y);
       const bool ok=hasSidonLift(X);
       X.pop_back();
       if(ok){possible=true;break;}
     }
     if(!possible){++sidonReject;return;}
   }
 }
''')
key = ' projectTwoPairs=getenv("R9_PROJECTED_TWO_PAIRS")!=nullptr;'
assert p.count(key)==1
p = p.replace(key,key+r'''
 originalSidon=getenv("R9_ORIGINAL_SIDON")!=nullptr;
 if(originalSidon)assert(TOTAL==9&&SIZ==12&&cap==0);
''')
key = ' printf("early-rejected='
assert p.count(key)==1
p = p.replace(key,' printf("sidon-lift-rejected=%lld\\n",sidonReject);\n'+key)
sys.stdout.write(p)
