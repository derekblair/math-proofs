import sys
from pathlib import Path
s=Path(sys.argv[1]).read_text()
def rep(a,b):
 global s
 assert s.count(a)==1,a
 s=s.replace(a,b)
rep('Row a,A;', 'Row a,A,spectralImbalance;')
rep('  struct Cut{U neg;uint32_t allowed,optionalZero,possibleOne,possibleTwo;int root;};'.lstrip(), 'struct Cut{U neg;uint32_t allowed,optionalZero,possibleOne,possibleTwo;int root;};')
rep(''' auto ordinary=[&](int loss,int freeCorr){''',''' // If e is nonconstant modulo the main cut, its two extensions give u+v and u-v.
 // For TOTAL=13 both imbalances have magnitude <=9. Cache constraints for strongest cuts.
 vector<pair<int,uint64_t>> geometry;
 if(TOTAL==13)for(int e=1;e<128;e++){
  int u=abs(spectralImbalance[e]);
  if(u<5 || chi(radical,e)<0)continue;
  assert(u<=9);
  uint64_t mask=0;
  for(int j=0;j<64;j++)if(chi(e,ys[j])<0)mask|=uint64_t(1)<<j;
  geometry.push_back({(m-9+u+1)/2,mask});
 }
 auto fitsGeometry=[&](uint64_t min1,uint64_t min2,uint64_t max1,uint64_t max2){
  for(auto [lo,h]:geometry)
   for(uint64_t mask:{h,~h}){
    if(popcount(mask&min1)+popcount(mask&min2)>m-lo)return false;
    if(popcount(mask&max1)+popcount(mask&max2)<lo)return false;
   }
  return true;
 };
 auto ordinary=[&](int loss,int freeCorr){''')
a='''     int lo=0,hi=0,enLo=0,enHi=0;
     for(auto c:cuts){'''
rep(a,'''     int lo=0,hi=0,enLo=0,enHi=0;
     uint64_t min1=0,min2=0,max1=0,max2=0,cbit=1;
     for(auto c:cuts){''')
rep('''      if(lo>m)return false;
     }
     return hi>=m&&enHi>=hTarget;''','''      if(lo>m)return false;
      uint32_t b=1u<<n;
      if(!(c.optionalZero&b))min1|=cbit;
      if(!(c.optionalZero&b)&&!(c.possibleOne&b))min2|=cbit;
      if((c.possibleOne|c.possibleTwo)&b)max1|=cbit;
      if(c.possibleTwo&b)max2|=cbit;
      cbit<<=1;
     }
     return hi>=m&&enHi>=hTarget&&fitsGeometry(min1,min2,max1,max2);''')
rep('''    int quality=1000, occLo=0,occHi=0,enLo=0,enHi=0;
    for(auto c:cuts){''','''    int quality=1000, occLo=0,occHi=0,enLo=0,enHi=0;
    uint64_t min1=0,min2=0,max1=0,max2=0,cbit=1;
    for(auto c:cuts){''')
rep('''     occHi+=(mask&c.possibleTwo)?2:bool(mask&c.possibleOne);
     if(occLo>m)return false;''','''     occHi+=(mask&c.possibleTwo)?2:bool(mask&c.possibleOne);
     if(!(c.optionalZero&mask))min1|=cbit;
     if(!(c.optionalZero&mask)&&!(c.possibleOne&mask))min2|=cbit;
     if((c.possibleOne|c.possibleTwo)&mask)max1|=cbit;
     if(c.possibleTwo&mask)max2|=cbit;
     cbit<<=1;
     if(occLo>m)return false;''')
rep('''    if(occHi<m||enHi<hTarget||(add&drop))return false;''','''    if(occHi<m||enHi<hTarget||(add&drop)||!fitsGeometry(min1,min2,max1,max2))return false;''')
rep(''' H(v);
 for(int i=0;i<128;i++)a[i]''',''' for(int i=0;i<128;i++)spectralImbalance[i]=bool(v[i]);
 H(spectralImbalance);
 H(v);
 for(int i=0;i<128;i++)a[i]''')
Path(sys.argv[2]).write_text(s)
