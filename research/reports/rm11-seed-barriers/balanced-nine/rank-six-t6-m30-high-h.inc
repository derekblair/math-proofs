// Included inside the outer (r_C) loop of the published two-term atlas.
// C++20. Generate complete residue-mask families in the quotient F_2^4.
map<int,set<unsigned>> masks;
for(int a=1;a<16;a++)for(int b=a+1;b<16;b++){
 for(int c=b+1;c<=16;c++){
  {
   for(int e=0;e<(c==16?1:2);e++){
    unsigned M=0; int l=c==16?3:4;
    for(int x=0;x<16;x++){
     auto chi=[&](int j){return 1-2*int(popcount(unsigned(x&j))%2);};
     int S=1+chi(a)+chi(b)+(l==4?(e?-1:1)*chi(c):0);
     if(S%3)M|=1u<<x;
    }
    for(int u=0;u<16;u++){unsigned A=0;for(int x=0;x<16;x++)if(M>>x&1)A|=1u<<(x^u);masks[l].insert(A);}
   }
  }
 }
}
assert(masks[3].size()==140);
size_t n4=0;for(unsigned M:masks[4]){int n=popcount(M);assert(n==4||n==10||n==16);n4++;}
assert(n4==981);
if(k==2)for(auto const& [l,F]:masks)for(unsigned M:F)cout<<"mask "<<l<<" "<<M<<'\n';
for(auto [om,zm]:patterns){
 unsigned dm=~(om|zm);
 int minw=popcount(om)+2*popcount(dm);
 auto ty=[&](int x){return (om>>x&1)?0:(dm>>x&1)?1:2;};
 for(int p=1;p<32;p++){
  array<unsigned,6> T{};
  int j=0;
  for(int x=0;x<32;x++)if(x<(x^p)){
   int a=ty(x),b=ty(x^p);if(a>b)swap(a,b);
   int idx=(a==0?b:a==1?b+2:5);
   T[idx]|=1u<<j++;
  }
  assert(j==16);
  for(auto const& [l,F]:masks)for(unsigned M:F){
   // No double/double in the nonzero residue class, nor unit/double in zero.
   if((T[3]&M)||(T[1]&~M))continue;
   int aoz=popcount(T[2]&M), adz=popcount(T[4]&M), azz=popcount(T[5]&M);
   int boz=popcount(T[2]&~M), bzz=popcount(T[5]&~M);
   int na=popcount(M), n1=popcount(T[1])+aoz;
   int base=na-n1; // all remaining nonzero pairs have magnitude 2 or 4
   for(int j4=0;j4<=azz;j4++){
    // Parseval: active magnitudes 1,2,4; inactive 0,3.
    int norm=n1+4*base+12*j4+9*boz;
    for(int e8=0;e8<=l;e8++){
     int d=l+3*e8;
     if(k==2&&l==3&&d==12)continue; // Exact grouped replay below.
     if(norm<d||(norm-d)%9)continue;
     int cc=(norm-d)/9;if(cc>12-l)continue;
     for(int f=0;f<=aoz;f++)for(int h=0;h<=bzz;h++){
      int wt=minw+2*(adz+azz+j4+boz+f+2*h);
      for(int gz=0;gz<=8;gz++){
       int q=4*wt-88+2*k-9*cc-d+gz;
       if(q<0||q%3||q/3>8)continue;
       high.insert({wt,q/3,cc,gz,d,l});
      }
     }
    }
   }
  }
 }
}

// Special l=3, d=12: normalized coefficients 8,8,8 on 0,a,b.
// In this aggregate branch G is unchanged (gz=0), r_C=2.
if(k==2)for(auto [om,zm]:patterns){
 unsigned dm=~(om|zm);
 int minw=popcount(om)+2*popcount(dm);
 auto ty=[&](int x){return (om>>x&1)?0:(dm>>x&1)?1:2;};
 const vector<int> vals[3]={{-1,1},{0},{-2,0,2}};
 for(int p=1;p<32;p++){
  array<pair<int,int>,16> T{};
  int j=0;
  for(int x=0;x<32;x++)if(x<(x^p))T[j++]={ty(x),ty(x^p)};
  assert(j==16);
  for(int a=1;a<16;a++)for(int b=a+1;b<16;b++)for(int shift=0;shift<4;shift++){
   array<array<int,4>,4> G{};array<int,4> N{};
   for(int x=0;x<16;x++){
    int z=shift^(int(popcount(unsigned(a&x))%2)+2*int(popcount(unsigned(b&x))%2));
    G[z][N[z]++]=x;
   }
   for(int last: {-12,0,12}){
    const int rhs[4]={(24+last)/4,(8-last)/4,(8-last)/4,(-8+last)/4};
    const int res[4]={0,2,2,1};
    set<pair<int,int>> state{{0,0}}; // (squared P norm, number of occupied Z sites)
    for(int z=0;z<4&&!state.empty();z++){
     set<array<int,3>> L{{0,0,0}}; // (signed sum, norm, occupancy)
     for(int x:G[z]){
      set<array<int,3>> K;
      auto [r,s]=T[x];
      for(auto [q,n,h]:L)for(int v:vals[r])for(int w:vals[s]){
       int u=v+w;
       if((u+6)%3!=res[z])continue;
       K.insert({q+u,n+u*u,h+int(r==2&&v!=0)+int(s==2&&w!=0)});
      }
      L.swap(K);
     }
     set<pair<int,int>> Q;
     for(auto [q,n,h]:L)if(q==rhs[z])for(auto [m,f]:state)Q.insert({m+n,f+h});
     state.swap(Q);
    }
    for(auto [n,h]:state){
     if(n<12||(n-12)%9)continue;
     int c=(n-12)/9, wt=minw+2*h;
     if(c>9)continue;
     // Keep every G-zero count. This is sufficient even in branches
     // where a three-magnitude-eight H row and changed G coexist.
     for(int gz=0;gz<=8;gz++){
      int q=4*wt-88+2*k-9*c-12+gz;
      if(q>=0&&q%3==0&&q/3<=8)high.insert({wt,q/3,c,gz,12,3});
     }
    }
   }
  }
 }
}
