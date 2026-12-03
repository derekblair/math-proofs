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
#include <fstream>
#include <string>
#include <vector>

using U=std::uint32_t;
using Cosets=std::array<U,16>;
using Basis=std::array<int,5>;
using Domains=std::array<U,32>;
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
long long lift_tests=0;
Cosets checked_source{},checked_target{};
int checked_origin=-1;
Basis checked_basis{};
std::array<int,4> checked_complement{};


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

// Apply bit translation in F_2^5 to a 32-bit subset.
U xor_translate(U set,int v){
    for(int k=0;k<5;k++)if(v>>k&1){
        const auto block=paritymask[1<<k];
        set=((set&block)>>(1<<k))|((set&~block)<<(1<<k));
    }
    return set;
}
bool linear_shear(int n,const std::array<U,16>& valid,std::array<int,16>& images){
    if(n>=16)return true;
    for(U candidates=valid[n];candidates;candidates&=candidates-1){
        const int a=std::countr_zero(candidates);
        bool ok=true;
        for(int i=0;i<n;i++){
            images[n+i]=a^images[i];
            if(!(valid[n+i]>>images[n+i]&1)){ok=false;break;}
        }
        if(ok&&linear_shear(2*n,valid,images))return true;
    }
    return false;
}
bool actual_lift(const std::array<int,32>& a,const std::array<int,32>& b){
    if(!control)++lift_tests;
    // Translate linear-map pairing on normals back to the primal map L.
    std::array<U,32> L{};
    for(unsigned x=0;x<32;x++)for(unsigned y=0;y<32;y++){
        bool ok=true;
        for(int i=1;i<32;i*=2)
            if((std::popcount(x&a[i])^std::popcount(y&b[i]))&1){ok=false;break;}
        if(ok){L[x]=U(1)<<y;break;}
    }
    std::array<U,16> valid{};
    for(int i=0;i<16;i++){
        U mapped=0;
        for(U s=checked_source[qindex[i]];s;s&=s-1)mapped|=L[std::countr_zero(s)];
        for(int t=0;t<32;t++)
            if(!(xor_translate(mapped,t)&~checked_target[quotient_image[i]]))valid[i]|=U(1)<<t;
        if(!valid[i])return false;
    }
    for(U translation=valid[0];translation;translation&=translation-1){
        int t=std::countr_zero(translation);
        std::array<U,16> translated{};
        for(int i=0;i<16;i++)translated[i]=xor_translate(valid[i],t);
        std::array<int,16> sh{};
        if(linear_shear(1,translated,sh)){
            if(!control){
                std::printf("AFFINE WITNESS target origin %d, translation %d, target rows",checked_origin,t);
                for(int x:checked_basis)std::printf(" %d",x);
                std::printf("; target complement");
                for(int x:checked_complement)std::printf(" %d",x);
                std::printf("; quotient basis");
                for(int k=1;k<16;k*=2)std::printf(" %d:%d",qindex[k],quotient_image[k]);
                std::printf("; L basis");
                for(int k=1;k<32;k*=2)std::printf(" %d",std::countr_zero(L[k]));
                std::printf("; shear");
                for(int k=1;k<16;k*=2)std::printf(" %d",sh[k]);
                std::puts("");
            }
            return true;
        }
    }
    return false;
}
// Search for a linear injection of all 31 nonzero normals. Index k
// enumerates the sums of the chosen source basis; used is the image span.
bool linear(int n,U used,const Domains& dom,
            const std::array<int,32>& src,std::array<int,32>& dst) {
    if(n==32)return actual_lift(src,dst);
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
    checked_source=source;checked_target=target;
    std::array<int,16> a{},b{};
    for(int i=0;i<16;i++){a[i]=std::popcount(source[i]);b[i]=std::popcount(target[i]);}
    std::sort(a.begin(),a.end());std::sort(b.begin(),b.end());
    for(int i=0;i<16;i++)if(a[i]>b[i])return false;
    if(!control)++shape_candidates;
    auto halves=[](U mask,int a){
        const int m=std::popcount(mask&paritymask[a]),n=std::popcount(mask&~paritymask[a]);
        return std::pair(std::min(m,n),std::max(m,n));
    };
    std::pair<int,int> src[16][32];
    for(int i=0;i<16;i++)for(int a=1;a<32;a++)src[i][a]=halves(source[i],a);
    for(int j=0;j<16;j++){
        U suffix[18][18]={};
        for(int b=1;b<32;b++){auto [lo,hi]=halves(target[j],b);suffix[lo][hi]|=U(1)<<b;}
        for(int lo=16;lo>=0;lo--)for(int hi=16;hi>=0;hi--)
            suffix[lo][hi]|=suffix[lo+1][hi]|suffix[lo][hi+1];
        for(int i=0;i<16;i++)for(int a=1;a<32;a++){
            const auto [lo,hi]=src[i][a];
            allowed[i][j][a]=suffix[lo][hi];
        }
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
long long near_full[33]={};
int scarcity=0;
void target_flats(int j){
    if(j==5){
        const auto space=span(rows);
        for(int origin:span(nonpivots)){
            ++flats;int missing=0;
            for(int x:space)missing+=peak[x^origin];
            if(missing>scarcity)continue;
            ++near_full[missing];
            checked_origin=origin;checked_basis=rows;checked_complement=nonpivots;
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

std::array<bool,512> peak_set(const std::string& seed,int expected,int indicator){
    assert(seed.size()==128);
    std::array<bool,512> out{};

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
        top=std::max(top,std::abs(w));count+=(out[a]=(std::abs(w)==28));
    }
    assert(top==28&&count==expected);
    const int check=indicator;
    if(check) {
        int best=0;
        for(int j=1;j<512;j++){int s=0;for(int x=0;x<512;x++)s+=sign[x]*sign[x^j];best=std::max(best,std::abs(s));}
        assert(best==check);
    }
    return out;
}
int main(int argc,char **argv){
    assert(argc==4);
    int i=std::stoi(argv[1]),j=std::stoi(argv[2]);
    assert(0<=i&&i<5&&0<=j&&j<5);
    std::ifstream input(argv[3]);assert(input);
    std::array<std::string,5> seeds;
    for(auto& s:seeds){input>>s;assert(input);}
    constexpr std::array<int,5> counts={210,210,210,244,267};
    constexpr std::array<int,5> indicators={40,32,56,48,64};
    const auto apeak=peak_set(seeds[i],counts[i],indicators[i]);
    const auto bpeak=peak_set(seeds[j],counts[j],indicators[j]);
    constexpr std::array<int,5> origins={73,292,89,68,7};
    constexpr std::array<Basis,5> bs={Basis{5,27,40,195,320},Basis{3,9,17,65,129},Basis{3,4,41,153,256},Basis{10,20,34,129,321},Basis{13,16,37,130,325}};
    constexpr std::array<int,5> density={30,26,28,30,32};
    if(counts[i]+counts[j]>512){
        std::printf("pair %d %d: peak supports must meet by cardinality (%d+%d>512)\n",i,j,counts[i],counts[j]);
        return 0;
    }
    peak=apeak;
    std::array<int,4> complement{};
    U pivot=0;for(unsigned x:bs[i])pivot|=std::bit_floor(x);
    int c=0;for(int b=0;b<9;b++)if(!(pivot>>b&1))complement[c++]=1<<b;
    assert(c==4);
    source=masks(origins[i],bs[i],complement,true);
    assert(std::popcount(source[0])==density[i]);scarcity=32-density[i];
    peak=bpeak;
    for(unsigned a=1;a<32;a++)for(unsigned x=0;x<32;x++)
        if(std::popcount(a&x)%2)paritymask[a]|=U(1)<<x;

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
    std::printf("pair %d %d: 5-flats %lld; near-full",i,j,flats);
    for(int k=0;k<=scarcity;k++)std::printf(" %lld",near_full[k]);
    std::printf("; occupancy %lld polar %lld arc-cuts %lld full lifts tested %lld surviving targets %lld\n",
                shape_candidates,polar_candidates,arc_cuts,lift_tests,accepted);
    assert(flats==52955952);
    return accepted ? 1 : 0;
}
