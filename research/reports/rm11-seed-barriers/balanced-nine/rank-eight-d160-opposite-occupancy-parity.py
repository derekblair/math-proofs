#!/usr/bin/env python3
"""Link exact opposite occupancy parity at partial and complete mean assignments."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
a="   if(!insert(avail,need&1))return false;"
assert s.count(a)==1
s=s.replace(a,a+r'''
   if(orientedOccupancy){
    bool determined=true;
    int constant=0;
    U occParity=0;
    for(int i=0;i<64;i++){
     unsigned type=0;
     const U y=U(1)<<yc[i];
     for(uint32_t v=masks[i];v;v&=v-1){
      const int j=(6-(cuts[i].root-2*loss+4*countr_zero(v)))/4;
      if(j==1||j==5)type|=2;
      else if((j==2||j==4)&&(y&free))type|=4;
      else type|=1;
     }
     if(popcount(type)!=1){determined=false;break;}
     if(type==2)constant^=1;
     if(type==4)occParity|=y;
    }
    if(determined&&!insert(occParity<<64,(m&1)^constant))return false;
   }
''')
a="   const U f=free&~pivotMask;"
assert s.count(a)==1
s=s.replace(a,r'''
   U row=0;
   for(U x=even;x;x&=x-1)row|=U(1)<<yc[tz(x)];
   row&=free;
   int b=(m-pc(odd))&1;
   while(row){
    const int j=tz(row);
    if(!basis[j]){basis[j]=row;rhs[j]=b;pivotMask|=U(1)<<j;break;}
    row^=basis[j];b^=rhs[j];
   }
   if(!row&&b)return false;
'''+a)
sys.stdout.write(s)
