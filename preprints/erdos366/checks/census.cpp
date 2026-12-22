// Independent check for the two tables of finite searches. Requires LP64, GMP and OpenMP.
// Build using g++ -std=c++20 -fopenmp -O3 census.cpp -l:libgmp.so.10 -o census
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <string>
#include <vector>
#include <omp.h>

using Word = unsigned long;
using Nat = __uint128_t;
static_assert(sizeof(Word) == 8);

// Only the mpz operations below are used. Declare the GMP 6 LP64 ABI here so
// the checker also works with the runtime library alone.
extern "C" {
struct Raw { int alloc, size; Word *limbs; };
void __gmpz_init(Raw *);
void __gmpz_clear(Raw *);
void __gmpz_set_ui(Raw *, Word);
void __gmpz_import(Raw *, size_t, int, size_t, int, size_t, const void *);
void __gmpz_mul(Raw *, const Raw *, const Raw *);
void __gmpz_mul_ui(Raw *, const Raw *, Word);
void __gmpz_mod(Raw *, const Raw *, const Raw *);
void __gmpz_gcd(Raw *, const Raw *, const Raw *);
int __gmpz_divisible_p(const Raw *, const Raw *);
void __gmpz_divexact(Raw *, const Raw *, const Raw *);
int __gmpz_perfect_square_p(const Raw *);
int __gmpz_root(Raw *, const Raw *, Word);
}
struct Big : Raw {
    Big() { __gmpz_init(this); }
    Big(const Big&) = delete;
    Big& operator=(const Big&) = delete;
    ~Big() { __gmpz_clear(this); }
    void set(Nat n) { __gmpz_import(this, 1, 1, sizeof n, 0, 0, &n); }
    bool one() const { return size==1 && limbs[0]==1; }
};
constexpr Nat cube(Nat x) { return x*x*x; }
constexpr Nat fourth(Nat x) { return x*x*x*x; }
constexpr Nat fifth(Nat x) { return fourth(x)*x; }
constexpr Nat X = cube(1000000000), L = 100000000000000;
template<unsigned... ps>
bool passes(Nat n) {
    return ((n%ps != 0 || n%(ps*ps)==0) && ...);
}
bool wheel(Nat n) {
    return passes<2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97>(n);
}

// This product includes the wheel primes. All valuations are stripped by
// the same procedure, so the wheel can only save work.
struct Product {
    Big primes;
    unsigned bound = 2;
    explicit Product(Nat cap) {
        while(fifth(bound)<cap) ++bound;
        std::vector<bool> composite(bound+1);
        __gmpz_set_ui(&primes,1);
        for(Word p=2;p<=bound;++p) if(!composite[p]) {
            __gmpz_mul_ui(&primes,&primes,p);
            for(Word j=p*p;j<=bound;j+=p) composite[j]=true;
        }
    }
};
struct Stats {
    Word kernels=0, tested=0, kept=0, hits=0;
    void add(const Stats& v) {
        kernels+=v.kernels; tested+=v.tested; kept+=v.kept; hits+=v.hits;
    }
    void print(const char *name) const {
        std::printf("%s kernels=%lu tested=%lu wheel=%lu hits=%lu\n",
            name,kernels,tested,kept,hits);
    }
};
struct Batch {
    static constexpr unsigned K=4096;
    const Product& product;
    std::array<Big,2*K> tree;
    std::array<Big,16> rem;
    std::array<Nat,K> orig;
    Big g,t;
    Stats total,small;
    unsigned used=0;
    explicit Batch(const Product& p):product(p){}
    bool accepted(Big& n, const Big& residue) {
        __gmpz_gcd(&g,&n,&residue);
        if(!g.one()) {
            __gmpz_mul(&t,&g,&g);
            if(!__gmpz_divisible_p(&n,&t)) return false;
            __gmpz_divexact(&n,&n,&t);
            for(;;) {
                __gmpz_gcd(&t,&n,&g);
                if(t.one()) break;
                __gmpz_divexact(&n,&n,&t);
            }
        }
        return __gmpz_perfect_square_p(&n) || __gmpz_root(&t,&n,3);
    }
    void classify(unsigned node, unsigned depth, const Big& parent) {
        auto& val=tree[node];
        auto& r=rem[depth];
        __gmpz_mod(&r,&parent,&val);
        if(node>=K) {
            if(node-K<used && accepted(val,r)) {
                Nat n=orig[node-K];
                ++total.hits;
                small.hits+=(n<X/10);
                #pragma omp critical
                std::printf("HIT at %lu%018lu\n",Word(n/1000000000000000000UL),
                            Word(n%1000000000000000000UL));
            }
        } else {
            classify(node*2,depth+1,r);
            classify(node*2+1,depth+1,r);
        }
    }
    void flush() {
        if(!used) return;
        for(unsigned i=used;i<K;++i) __gmpz_set_ui(&tree[K+i],1);
        for(unsigned i=K-1;i>0;--i) __gmpz_mul(&tree[i],&tree[2*i],&tree[2*i+1]);
        classify(1,0,product.primes);
        used=0;
    }
    void submit(Nat n) {
        assert(n>0);
        ++total.tested; small.tested+=(n<X/10);
        if(!wheel(n)) return;
        ++total.kept; small.kept+=(n<X/10);
        tree[K+used].set(n);
        orig[used++]=n;
        if(used==K) flush();
    }
};
std::vector<bool> squarefree(Word cap) {
    std::vector<bool> good(cap+1,true);
    for(Word q=2;q*q<=cap;++q)
        for(Word j=q*q;j<=cap;j+=q*q) good[j]=false;
    return good;
}
struct Block { Nat a; Word lo,hi; };
void general(Nat cap, bool reverse) {
    Word last=1;
    while(fourth(last+1)<=cap) ++last;
    auto sf=squarefree(last);
    Product product(cap+1);
    Stats total,small;
    std::vector<Block> jobs;
    constexpr Word step=131072;
    // Split long streams into equal ranges, testing a^3 ≤ cap / A at the edge.
    for(Word b=1;b<=last;++b) if(sf[b]) {
        Nat rem=cap/fourth(b);
        for(Word c=1;fifth(c)<=rem;++c) if(sf[c] && std::gcd(b,c)==1) {
            Nat A=fourth(b)*fifth(c);
            total.kernels++; small.kernels+=(A<=X/10);
            Nat lim=cap/A;
            for(Word lo=1;cube(lo)<=lim;lo+=step)
                jobs.push_back({A,lo,cube(lo+step-1)<=lim ? lo+step : 0});
        }
    }
    std::printf("kernels=%lu batches=%zu bound=%u\n",total.kernels,jobs.size(),product.bound);
    std::fflush(stdout);
    #pragma omp parallel
    {
        Batch batch(product);
        #pragma omp for schedule(dynamic,8)
        for(size_t i=0;i<jobs.size();++i) {
            auto [A,lo,hi]=jobs[i];
            if(!hi) {
                hi=lo;
                while(A*cube(hi)<=cap) ++hi;
            }
            for(Word a=lo;a<hi;++a) {
                Nat m=A*cube(a);
                if(m>1 || reverse) batch.submit(reverse?m+1:m-1);
            }
        }
        batch.flush();
        #pragma omp critical
        { total.add(batch.total); small.add(batch.small); }
    }
    if(cap==X) small.print("10^26");
    total.print(reverse?"reverse":"forward");
}
void cubes() {
    Product product(L*L+L+1);
    Stats total;
    auto sf=squarefree(50000);
    std::vector<Word> factors;
    for(Word b=1;cube(b)<L;++b) if(sf[b] && b%3)
        for(Nat u=cube(b);u<L;u*=3) factors.push_back(Word(u));
    #pragma omp parallel
    {
        Batch batch(product);
        #pragma omp for schedule(dynamic,1)
        for(size_t i=0;i<factors.size();++i) {
            for(Word y=1;Nat(y)*y*factors[i]<L;++y) if(y%3) {
                Nat x=1+Nat(y)*y*factors[i];
                Nat q=x*x+x+1;
                batch.submit(q%3==0?q/3:q);
            }
        }
        batch.flush();
        #pragma omp critical
        total.add(batch.total);
    }
    total.print("cubes");
}
void quartics() {
    Product product(L*L+1);
    Batch batch(product);
    auto sf=squarefree(50000);
    std::vector<Word> odds;
    for(Word b=1;cube(b)<=L+1;b+=2) if(sf[b]) {
        for(Word a=1;Nat(a)*a*cube(b)<=L+1;a+=2) odds.push_back(a*a*b*b*b);
    }
    std::sort(odds.begin(),odds.end());
    assert(std::adjacent_find(odds.begin(),odds.end())==odds.end());
    Word even=0,odd=0;
    auto test=[&](Word x){
        if(x<2 || x>L) return;
        Word y=x+1;
        while(y%2==0) y/=2;
        if(!std::binary_search(odds.begin(),odds.end(),y)) return;
        (x%2 ? odd : even)++;
        Nat quad=Nat(x)*x+1;
        batch.submit(quad/(1+x%2));
    };
    for(auto u:odds){
        test(u+1);
        test(2*u+1);
        if(u>1 && u<=L/2) {
            Word x=2*u-1;
            Word w=u-1;
            while(w%2==0) w/=2;
            if(std::binary_search(odds.begin(),odds.end(),w)) test(x);
        }
    }
    batch.flush();
    std::printf("odd powerful=%zu even=%lu odd=%lu\n",odds.size(),even,odd);
    batch.total.print("quartics");
}
int main(int argc,char **argv) {
    if(argc!=2) return 2;
    std::string mode=argv[1];
    if(mode=="main") general(X,false);
    else if(mode=="reverse") general(10000000,true);
    else if(mode=="small") general(10000000,false);
    else if(mode=="cubes") cubes();
    else if(mode=="quartics") quartics();
    else return 2;
}
