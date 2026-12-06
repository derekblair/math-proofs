#define main production_main
#include "directional.cpp"
#undef main
bool brute(W n) {
    for(W p=2;p*p<=n;++p) if(n%p==0) {
        unsigned e=0;
        do {n/=p; ++e;} while(n%p==0);
        if(e==1)return false;
    }
    return n==1;
}
int main() {
    Test s(U(1000000000000000ULL));
    static constexpr W p=101,q=103,r=1009,z=1013;
    std::vector<W> vals={1,2,p,q,p*p,p*p*p,p*p*q*q*q,
        p*q*q*q,r*r,r*r*r,r*r*r*z,r*r*z*z,p*p*r*r*r};
    for(W n:vals) {
        auto before=s.hits;
        s.add(n); s.flush();
        if(s.hits-before!=brute(n)){std::cerr<<"Mismatch "<<n<<" got "<<(s.hits-before)<<" want "<<brute(n)<<std::endl; return 1;}
    }
    auto before=s.hits;
    W count=0;
    for(unsigned i=0;i<4433;++i) {
        W a=vals[i%vals.size()];
        s.add(a); count+=brute(a);
    }
    s.flush();
    assert(s.hits-before==count);
    std::clog<<"exact synthetic controls passed: individual="<<vals.size()
        <<" batched=4433 positives="<<count<<'\n';
}
