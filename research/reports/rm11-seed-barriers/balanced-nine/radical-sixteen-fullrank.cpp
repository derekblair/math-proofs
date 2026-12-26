// Exhaustive normalization and screening for the sixteen-defect remainder.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using U=uint64_t;
int sn;
int wgt[256],phase[256],out[256];
int row[8],allowed[9][128];
long long nodes[9]={}, w8=0, moments=0, inverse=0;
constexpr std::array<int,3> quotas={120,96,40};
inline int pop(unsigned x){return std::popcount(x);}
void leaf(std::array<int,3> hist){
    if(hist!=quotas)return;
    ++w8;
    for(unsigned m=0;m<256;m++)if(pop(m)<=2){
       int parity=0;
       for(unsigned x=m;x<256;x=(x+1)|m)parity^=(out[x]!=0);
       if(parity)return;
    }
    ++moments;
    int h[256];
    for(int i=0;i<256;i++) h[i]=(out[i]+16)%3-1;
    for(int w=1;w<256;w*=2)for(int j=0;j<256;j+=2*w)for(int x=j;x<j+w;x++){
       const int A=h[x],B=h[x+w];h[x]=A+B;h[x+w]=A-B;
    }
    int given[256]={};
    given[0]=1;
    for(int j=0;j<8;j++)given[1<<j]=1;
    for(int j=0;j<7;j++){
        int a=0;for(int i=0;i<8;i++)if(row[i]>>j&1)a|=1<<i;
        if(given[a])return;
        given[a]=(sn>>j&1)?-1:1;
    }
    for(int a=0;a<256;a++)
        if(given[a]?h[a]!=4*given[a]:std::abs(h[a])!=12)return;
    ++inverse; printf("inverse match (%d)",sn);for(auto z:row)printf(" %d",z);puts("");fflush(stdout);
}
void dfs(int r,int prev,unsigned tied,std::array<int,3> hist){
    ++nodes[r];
    if(r==8){leaf(hist);return;}
    int n=1<<r;
    for(int q=prev;q<128;q++){
        if(!(pop(q)&1))continue; // xor of all support points is zero.
        if((tied&((q>>1)&~q)))continue; // lex columns within same sign group
        auto update=hist;
        bool ok=true;
        for(int i=0;i<n;i++){
            int p=phase[i]^q;
            int o=allowed[wgt[i]+1][p];
            if(o==99||++update[std::abs(o)/4]>quotas[std::abs(o)/4]){ok=false;break;}
            phase[n+i]=p;out[n+i]=o;
        }
        if(ok){row[r]=q;dfs(r+1,q,tied&~(q^(q>>1)),update);}
    }
}
int main(){
    for(unsigned i=0;i<256;i++)wgt[i]=pop(i);
    for(int neg:{4,6}){
        sn=(1<<neg)-1;
        unsigned tied=63u&~(sn^(sn>>1));
        for(int k=0;k<=8;k++)for(unsigned z=0;z<128;z++){
            const int w=16-2*(k+pop(sn^z));
            allowed[k][z]=std::abs(w)<=8?w:99;
        }
        phase[0]=0;out[0]=allowed[0][0];
        std::array<int,3> hist{};++hist[std::abs(out[0])/4];
        dfs(0,0,tied,hist);
        for(auto a:nodes)printf("%lld ",a);
        printf(" counts %lld %lld %lld\n",w8,moments,inverse);
        fflush(stdout);
    }
    assert(w8==105704&&moments==105704&&inverse==1011);
}
