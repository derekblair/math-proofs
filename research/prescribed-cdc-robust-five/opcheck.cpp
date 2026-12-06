#define main census_main
#include "paircheck.cpp"
#undef main
#include <cassert>
#include <random>

int basis_to_leaf(int pv){
    int w=0;
    for(int k=0;k<4;k++)w|=((pv>>(k+4)&1)*2+(pv>>k&1))<<(2*k);
    int a=1;for(int k=0;k<4;k++)a^=w>>(2*k)&3;
    return w|(a<<8);
}
int leaf_to_basis(int f){
    int p=0,v=0;
    for(int k=0;k<4;k++){
      p|=(f>>(2*k+1)&1)<<k;v|=(f>>(2*k)&1)<<k;
    }
    return 16*p+v;
}
int recolor(int f, const int *palette){
    int w=0;
    for(int k=0;k<5;k++)w|=palette[f>>(2*k)&3]<<(2*k);
    return w;
}
int slow_join(int a,int b){
    static int first[4]={0,2,1,3},second[4]={0,3,2,1};
    return leaf_to_basis(recolor(basis_to_leaf(a),first)^recolor(basis_to_leaf(b),second));
}
int slow_tau(int a){
    static int palette[4]={0,1,3,2};
    return leaf_to_basis(recolor(basis_to_leaf(a),palette));
}
int main(){
    init();initC();
    for(int a=0;a<256;a++){
      assert(slow_tau(a)==tau[a]);
      for(int b=0;b<256;b++)assert((lm[a]^rm[b])==slow_join(a,b));
    }
    array<int,5> perm{0,1,2,3,4};int q=0;
    do {
      for(int a=0;a<256;a++){
        int f=basis_to_leaf(a),g=0;
        for(int i=0;i<5;i++)g|=((f>>(2*i))&3)<<(2*perm[i]);
        assert(pl[q][a]==leaf_to_basis(g));
      }
      q++;
    } while(next_permutation(perm.begin(),perm.end()));
    mt19937_64 rng(8063);
    for(int k=0;k<800;k++){
      F a,b,expect;
      for(int z=0;z<4;z++){a.b[z]=rng()&rng();b.b[z]=rng()&rng();}
      each(a,[&](int x){
        each(b,[&](int y){expect.set(x^y);});});
      assert(conv(a,b)==expect);
      expect=F{};
      each(a,[&](int x){each(b,[&](int y){
        int j=slow_join(x,y);expect.set(j);expect.set(slow_tau(j));});});
      assert(combine(a,b)==expect);
    }
    cerr<<"65,536 direct standard-palette oriented-point products, all 30,720 label-action values, and 800 literal dense XOR convolutions and forks: PASS"<<endl;
}
