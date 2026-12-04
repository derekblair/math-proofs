#!/usr/bin/env python3
"""Known opposite choices must admit a high-rank Sidon lift in the four-chart branch."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
a="bool originalSidon=false;"
assert s.count(a)==1
s=s.replace(a,a+r'''
bool sidonFourHighRank=false;
int affineSpanRank(U sites,int origin){
 array<int,7> piv{};
 int r=0;
 for(U w=sites;w;w&=w-1){
  int x=tz(w)^origin;
  for(int j=6;j>=0;j--)if(x>>j&1){
   if(piv[j])x^=piv[j];
   else{piv[j]=x;++r;break;}
  }
 }
 return r;
}
''')
a="    if(need<0||need>left||corr>freeCorr)return false;"
assert s.count(a)==1
s=s.replace(a,a+r'''
    if(sidonFourHighRank&&!p&&(!in||left<=18||(corr>0&&left%4==0))){
     vector<int> fixed=X;
     U selected=0,eligible=0;
     for(int x:X)selected|=U(1)<<x;
     for(int x=0;x<128;x++)if(a[x])eligible|=U(1)<<x;
     for(size_t i=0;i<P.size();i++){
      if(in>>i&1){selected|=U(1)<<P[i];fixed.push_back(P[i]);}
      else if(!(avail>>i&1))eligible&=~(U(1)<<P[i]);
     }
     if((selected&~eligible)||pc(eligible)<9)return false;
     const int pad=9-int(fixed.size()),origin=X.front();
     if(pad<0||affineSpanRank(selected,origin)+pad<6||
           affineSpanRank(eligible,origin)<6||!hasSidonLift(fixed))return false;
    }
''')
a=' noOriginalFourCircuit=getenv("R9_NO_ORIGINAL_FOUR_CIRCUIT")!=nullptr;'
if s.count(a)==0:a=' originalSidon=getenv("R9_ORIGINAL_SIDON")!=nullptr;'
assert s.count(a)==1
s=s.replace(a,a+r'''
 sidonFourHighRank=getenv("R9_SIDON_FOUR_HIGH_RANK")!=nullptr;
 if(sidonFourHighRank)assert(originalSidon&&TOTAL==9&&SIZ==12&&cap==0&&k==4&&ambientMinimum>=12);
''')
# The main checks need TOTAL/k/SIZ; defer the new check until the signed bank is parsed.
check=" if(sidonFourHighRank)assert(originalSidon&&TOTAL==9&&SIZ==12&&cap==0&&k==4&&ambientMinimum>=12);"
s=s.replace(check,"")
a=" if(noOriginalFourCircuit)assert(TOTAL==9&&SIZ==12&&cap==0);"
if s.count(a)==0:a=" if(originalSidon)assert(TOTAL==9&&SIZ==12&&cap==0);"
assert s.count(a)==1
s=s.replace(a,a+"\n"+check)
sys.stdout.write(s)
