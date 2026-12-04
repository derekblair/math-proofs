#!/usr/bin/env python3
"""Add exact three-unknown projected pair completion to the directed W9 replay."""
import sys
p=sys.stdin.read()
key=" if(projectTwoPairs&&k==7){"
assert p.count(key)==1
p=p.replace(key,r'''
 if(projectTwoPairs&&k==6){
  U known=0;
  for(int x:X)known|=U(1)<<x;
  const U eligible=~known;
  vector<pair<int,int>> need;
  for(int d:requiredDoublePairs){
   int c=0;
   for(int x:X)if(x<(x^d)&&((known>>(x^d))&1))++c;
   if(c<2)need.emplace_back(2-c,d);
  }
  if(!need.empty()){
   sort(need.rbegin(),need.rend());
   const auto [required,d0]=need.front();
   auto cross=[&](int x,int d){return int((known>>(x^d))&1);};
   auto okay=[&](int a,int b,int c){
     for(auto [m,d]:need){
       int v=cross(a,d)+cross(b,d)+cross(c,d);
       v+=int((a^b)==d)+int((a^c)==d)+int((b^c)==d);
       if(v<m)return false;
     }
     return true;
   };
   bool possible=false;
   vector<int> one;
   for(int x:X)if((eligible>>(x^d0))&1)one.push_back(x^d0);
   if(required==2){
    // Either two cross-pairs, or one cross-pair plus the unique
    // possibility of an edge among the remaining two unknown points.
    for(int a:one)for(int b:one)if(a<b&&!possible)
     for(U t=eligible&~((U(1)<<a)|(U(1)<<b));t&&!possible;t&=t-1)
      possible=okay(a,b,tz(t));
    for(int a:one)if(!possible)
     for(U t=eligible&~(U(1)<<a);t&&!possible;t&=t-1){
       int b=tz(t),c=b^d0;
       if(b<c&&c!=a&&(eligible>>c&1))possible=okay(a,b,c);
     }
   }else{
    for(int a:one)if(!possible)
     for(U t=eligible&~(U(1)<<a);t&&!possible;t&=t-1)
      for(U u=(t&(t-1));u&&!possible;u&=u-1)
       possible=okay(a,tz(t),tz(u));
    for(U t=eligible;t&&!possible;t&=t-1){
     int a=tz(t),b=a^d0;
     if(a<b&&(eligible>>b&1))
      for(U u=eligible&~((U(1)<<a)|(U(1)<<b));u&&!possible;u&=u-1)
       possible=okay(a,b,tz(u));
    }
   }
   if(!possible)return;
  }
 }else''' + key)
key="&&(k==7||k==8||k==9)"
assert p.count(key)==1
p=p.replace(key,"&&(k==6||k==7||k==8||k==9)")
sys.stdout.write(p)
