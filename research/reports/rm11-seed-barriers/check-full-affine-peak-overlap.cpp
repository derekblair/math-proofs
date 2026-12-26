// g++ -std=c++20 -O3 check-full-affine-peak-overlap.cpp -o /tmp/affine-overlap
// /tmp/affine-overlap
// Exact integer obstruction for P -> complement(P), where P is the Walsh
// maximum support of the single published nine-bit seed.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string_view>
#include <utility>

using U=std::uint32_t;
using Cosets=std::array<U,16>;
using Basis=std::array<int,5>;
using Domains=std::array<U,32>;
constexpr std::string_view seed=
    "68B7EF2DA03B0D3EA00DB6A96DD99AEAFDB9C842B6D5DC8C4526CE0DD29020DBB75FE3314568344E73688FF0CB2482E065231869E1AA4583765CC491F8A8DB12";
#ifdef RECHECK_NO_ARC
constexpr std::array<int,16> qindex={0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15};
#else
constexpr std::array<int,16> qindex={0,1,4,5,8,9,12,13,2,3,6,7,10,11,14,15};
#endif
std::array<bool,512> peak{};
std::array<U,32> paritymask{};
U allowed[16][16][32];
int quotient_image[16];
long long flats=0, shape_candidates=0, polar_candidates=0, arc_cuts=0, accepted=0;
bool control=false;

template<size_t N> std::array<int,1u<<N> span(const std::array<int,N>& basis) {
    std::array<int,1u<<N> a{};
    for(unsigned i=0;i<N;i++)
        for(unsigned j=0;j<(1u<<i);j++) a[(1u<<i)+j]=a[j]^basis[i];
    return a;
}
Cosets masks(int origin,const Basis& b,const std::array<int,4>& c,bool want_peaks){
    const auto v=span(b);
    const auto q=span(c);
    Cosets out{};
    for(int i=0;i<16;i++) for(int j=0;j<32;j++)
        if(peak[origin^q[i]^v[j]]==want_peaks) out[i]|=U(1)<<j;
    return out;
}

// Search for a linear injection of all 31 nonzero normals. Index k
// enumerates the sums of the chosen source basis; used is the image span.
bool linear(int n,U used,const Domains& dom,
            const std::array<int,32>& src,std::array<int,32>& dst) {
    if(n==32)return true;
    for(U options=dom[src[n]]&~used;options;options&=options-1){
        const int x=std::countr_zero(options);
        U next=used;
        bool ok=true;
        for(int j=0;j<n;j++){
            const int z=x^dst[j];
            if(!(dom[src[n+j]]>>z&1)){ok=false;break;}
            dst[n+j]=z;
            next|=U(1)<<z;
        }
        if(ok&&linear(2*n,next,dom,src,dst))return true;
    }
    return false;
}

bool compatible_dual(Domains dom){
    if(!control)++polar_candidates;
    #ifndef RECHECK_NO_ARC
    bool changed=true;
    while(changed){
        changed=false;
        for(int a=1;a<32;a++)for(int b=a+1;b<32;b++){
            const int c=a^b;
            if(c<b)continue;
            U A=0,B=0,C=0;
            for(U x=dom[a];x;x&=x-1)for(U y=dom[b];y;y&=y-1){
                const int i=std::countr_zero(x),j=std::countr_zero(y);
                if(dom[c]>>(i^j)&1){A|=U(1)<<i;B|=U(1)<<j;C|=U(1)<<(i^j);}
            }
            if(!A){if(!control)++arc_cuts;return false;}
            changed|= A!=dom[a]||B!=dom[b]||C!=dom[c];
            dom[a]=A;dom[b]=B;dom[c]=C;
        }
    }
    #endif
    std::array<int,32> src{},dst{};
    U used=1;
    for(int n=1;n<32;n*=2){
        int a=0, best=10000;
        for(int b=1;b<32;b++)if(!(used>>b&1)&&std::popcount(dom[b])<best){
            #ifdef RECHECK_NO_ARC
            if(b!=(n))continue;
            #endif
            a=b;best=std::popcount(dom[b]);
        }
        assert(a);
        for(int j=0;j<n;j++){
            src[n+j]=src[j]^a;
            used|=U(1)<<src[n+j];
        }
    }
    return linear(1,1,dom,src,dst);
}

bool quotient(int n,unsigned used,const Domains& dom){
    if(n==16)return compatible_dual(dom);
    for(unsigned unmatched=(~used)&65535;unmatched;unmatched&=unmatched-1){
        const int x=std::countr_zero(unmatched);
        unsigned next=used;
        for(int j=0;j<n;j++){
            quotient_image[n+j]=x^quotient_image[j];
            next|=1u<<quotient_image[n+j];
        }
        Domains child{};
        bool ok=true;
        for(int a=1;a<32;a++){
            child[a]=dom[a];
            for(int j=n;j<2*n&&child[a];j++) child[a]&=allowed[qindex[j]][quotient_image[j]][a];
            if(!child[a]){ok=false;break;}
        }
        if(ok&&quotient(2*n,next,child))return true;
    }
    return false;
}

bool coset_screen(const Cosets& source,const Cosets& target){
    std::array<int,16> a{},b{};
    for(int i=0;i<16;i++){a[i]=std::popcount(source[i]);b[i]=std::popcount(target[i]);}
    std::sort(a.begin(),a.end());std::sort(b.begin(),b.end());
    for(int i=0;i<16;i++)if(a[i]>b[i])return false;
    if(!control)++shape_candidates;
    auto halves=[](U mask,int a){
        const int m=std::popcount(mask&paritymask[a]),n=std::popcount(mask&~paritymask[a]);
        return std::pair(std::min(m,n),std::max(m,n));
    };
    for(int i=0;i<16;i++)for(int j=0;j<16;j++)for(int a=1;a<32;a++){
        const auto [s0,s1]=halves(source[i],a);
        U result=0;
        for(int b=1;b<32;b++){
            const auto [t0,t1]=halves(target[j],b);
            if(s0<=t0&&s1<=t1)result|=U(1)<<b;
        }
        allowed[i][j][a]=result;
    }
    Domains dom{};
    for(int a=1;a<32;a++){
        dom[a]=allowed[0][0][a];
        if(!dom[a])return false;
    }
    quotient_image[0]=0;
    return quotient(1,1,dom);
}

Basis rows{};
std::array<int,4> nonpivots{};
std::array<int,5> pivots{};
Cosets source;
long long near_full[3]={};
void target_flats(int j){
    if(j==5){
        const auto space=span(rows);
        for(int origin:span(nonpivots)){
            ++flats;int missing=0;
            for(int x:space)missing+=peak[x^origin];
            if(missing>2)continue;
            ++near_full[missing];
            if(coset_screen(source,masks(origin,rows,nonpivots,false)))++accepted;
        }
        return;
    }
    int free_bits=0;
    for(int x:nonpivots)if(x<(1<<pivots[j]))free_bits|=x;
    for(int u=free_bits;;u=(u-1)&free_bits){
        rows[j]=(1<<pivots[j])|u;
        target_flats(j+1);
        if(!u)break;
    }
}

int main(){
    std::array<int,512> sign{};
    for(int x=0;x<512;x++){
        const char c=seed[x/4];
        const int a=c<='9'?c-'0':c-'A'+10;
        sign[x]=(a>>(3-x%4)&1)?-1:1;
    }
    int top=0,count=0;
    for(int a=0;a<512;a++){
        int w=0;
        for(int x=0;x<512;x++)w+=(std::popcount(unsigned(a&x))%2)?-sign[x]:sign[x];
        top=std::max(top,std::abs(w));count+=(peak[a]=(std::abs(w)==28));
    }
    assert(top==28&&count==210);
    for(unsigned a=1;a<32;a++)for(unsigned x=0;x<32;x++)
        if(std::popcount(a&x)%2)paritymask[a]|=U(1)<<x;
    source=masks(73,{5,27,40,195,320},{1,2,8,64},true);
    assert(std::popcount(source[0])==30);
    control=true;
    // Identity works when the target support is itself, and when all
    // destination points are allowed. The first control has tight counts.
    Cosets full;full.fill(~U(0));
    assert(coset_screen(source,source)&&coset_screen(source,full));
    // A nontrivial block-affine image of the same support must pass.
    Cosets transformed{};
    for(unsigned q=0;q<16;q++)for(unsigned y=0;y<32;y++){
        const unsigned Q=((q<<1)|(q>>3))&15u;
        const unsigned Y=(((y<<2)|(y>>3))&31u)^q^19u;
        if(source[q]>>y&1u)transformed[Q]|=1u<<Y;
    }
    assert(coset_screen(source,transformed));
    control=false;
    for(unsigned pivot_mask=1;pivot_mask<512;pivot_mask++){
        if(std::popcount(pivot_mask)!=5)continue;
        int i=0,j=0;
        for(int k=0;k<9;k++)
            if(pivot_mask>>k&1)pivots[i++]=k;
            else nonpivots[j++]=1<<k;
        target_flats(0);
    }
    std::printf("5-flat census %lld, missing 0/1/2: %lld %lld %lld\n",
                flats,near_full[0],near_full[1],near_full[2]);
    std::printf("occupancy-compatible target flats %lld; quotient candidates with nonempty polar domains %lld\n",
                shape_candidates,polar_candidates);
    std::printf("arc-consistency contradictions %lld; targets admitting linear polar bijections %lld\n",
                arc_cuts,accepted);
    assert(flats==52955952&&near_full[0]==18&&near_full[1]==78&&near_full[2]==583);
    assert(shape_candidates==678&&polar_candidates==29988&&accepted==0);
    #ifdef RECHECK_NO_ARC
    assert(arc_cuts==0);
    #else
    assert(arc_cuts==29952);
    #endif
}
