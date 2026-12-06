// Each old-five cut m sees two known root placements, for x=0 and 1.
// All needed costs depend on four codebook indices; R0=18 means skip x=0.
std::array<uint8_t,19*18*18*18> cutLookup{};
int cutIndex(int R0,int R1,int S0,int S1){
 return ((R0*18+R1)*18+S0)*18+S1;
}
void init_cut_lookup(){
 for(int R0=0;R0<19;R0++)for(int R1=0;R1<18;R1++)
 for(int S0=0;S0<18;S0++)for(int S1=0;S1<18;S1++){
  unsigned allowed=0;
  for(int a=0;a<=4;a++)for(int b=0;b<=4;b++)if(abs(a-b)<=1){
   int d=idC(pt(a,b));
   if((R0==18||ok[product[d][S0]][R0])&&ok[product[d][S1]][R1])allowed|=pt(4-a,4-b);
  }
  cutLookup[cutIndex(R0,R1,S0,S1)]=idC(canonC(allowed));
 }
}
C fast_demand(End const&R,Part const&S,int knownMask){
 C c;
 for(int m=0;m<16;m++){
  int x=2*m;
  c.a[m]=cutLookup[cutIndex(m?R.c[x]:18,R.c[x|1],S.c[x&knownMask],S.c[(x|1)&knownMask])];
 }
 return c;
}
