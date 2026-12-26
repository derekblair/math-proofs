#!/usr/bin/env python3
"""Bound required correction-pair multiplicities before a local subset is complete."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
a='void search(U in,U avail){'
assert s.count(a)==1
s=s.replace(a,r'''
U xorPermute(U s,int d){
 static const auto halves=[]{
  array<U,7> m{};
  for(int j=0;j<7;j++)for(int x=0;x<128;x++)if(!(x>>j&1))m[j]|=U(1)<<x;
  return m;
 }();
 for(unsigned x=d;x;x&=x-1){
  const int j=countr_zero(x),stride=1<<j;
  const U m=halves[j];
  s=((s&m)<<stride)|((s&~m)>>stride);
 }
 return s;
}
bool prefixPairCapacity(U in,U avail,int need){
 U selected=0,free=0;
 for(int x:positive)selected|=U(1)<<x;
 for(;in;in&=in-1)selected|=U(1)<<N[tz(in)];
 for(U u=avail&~Z;u;u&=u-1)free|=U(1)<<N[tz(u)];
 for(int d:requiredDoublePairs){
  const U A=xorPermute(selected,d),B=xorPermute(free,d);
  int have=pc(A&selected)/2;
  int add=min(need,pc(B&selected));
  int further=min((need-add)/2,pc(B&free)/2);
  if(have+add+further+TOTAL-k<2)return false;
 }
 return true;
}
'''+a)
a='  if(!need||need==left){acceptSet(need?in|avail:in);return;}'
assert s.count(a)==1
s=s.replace(a,'  if(projectTwoPairs&&need>2&&!prefixPairCapacity(in,avail,need))return;\n'+a)
print(s,end="")
