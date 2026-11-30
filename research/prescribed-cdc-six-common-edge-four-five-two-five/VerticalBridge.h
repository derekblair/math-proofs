// Native marks use high B and low A. For distinct omitted x=0,y the
// B-line at F and the C-line at H have a common extension iff their
// unavailable-direction coefficient tests at x and y both vanish.
inline int component(int packedL,int j){
 static int L[4]{0,2,1,3};
 if(j<5)return L[packedL>>(2*j)&3];
 int last=2;for(int k=0;k<5;k++)last^=packedL>>(2*k)&3;
 return L[last];
}
inline int littleEll(int c){return (c>>1)^(c&1);}
inline unsigned bridgeBits(Part f,Part h,int y,int hMask){
 unsigned u=0,v=0,w=0;
 for(U q=f.f;q;q&=q-1){
  int a=packed(3,countr_zero(q),true);
  u|=1u<<(2*littleEll(component(a,y))+(component(a,0)>>1));
 }
 for(U q=h.f;q;q&=q-1){
  int a=packed(hMask,countr_zero(q),true);
  v|=1u<<(2*(component(a,y)>>1)+littleEll(component(a,0)));
 }
 for(unsigned U0=u;U0;U0&=U0-1)for(unsigned V0=v;V0;V0&=V0-1)
  w|=1u<<(countr_zero(U0)^countr_zero(V0));
 return w;
}
inline int anchorBit(int p,int omission,int at){
 if(omission==at)return 0;
 int k=at-(at>omission);
 return k<4?p>>k&1:popcount(unsigned(p))&1;
}
inline bool verticalPossible(F known,F unknown,int side,int y,unsigned bridge){
 unsigned own=cabs(known),other=cabs(unknown);
 if(!own)return true;
 if(!y)return false;
 for(;other;other&=other-1){
  int a=countr_zero(other);bool canDisjoint=true;
  for(unsigned k=own;k;k&=k-1){
   int b=countr_zero(k);
   int u=side?b:a,v=side?a:b;
   int idx=2*anchorBit(u,0,y)+anchorBit(v,y,0);
   if(bridge>>idx&1){canDisjoint=false;break;}
  }
  if(canDisjoint)return true;
 }
 return false;
}
