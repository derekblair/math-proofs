#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
using I = std::int64_t;
using U = std::uint64_t;
using W = unsigned __int128;
constexpr I logscale = I(1) << 40;
constexpr U valscale = U(1) << 40;
constexpr int saturate = 32 * 1024;
constexpr int max_n = 54999;
constexpr int last_k = 1599;
#ifndef KL_LAMBDA_SCALE
#define KL_LAMBDA_SCALE 4096
#endif
constexpr I lambda_scale = KL_LAMBDA_SCALE;
constexpr W tail = W(1) << 16; // 2^-64 at scale 2^80

W readwide() {
    std::string s;
    std::cin >> s;
    W val = 0;
    assert(!s.empty() && s.size() <= 28);
    for (char c : s) {
        assert(c >= '0' && c <= '9');
        val = 10 * val + (c - '0');
    }
    return val;
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::vector<std::pair<U,W>> ar;
#ifdef KL_CUSTOM_RATES
    unsigned checks;
    std::cin >> checks;
    assert(2 <= checks && checks <= 46);
    for (unsigned j=0; j<checks; ++j) {
        U a;
        std::cin >> a;
        ar.push_back({a, readwide()});
        assert(0 < a && a <= 65536);
        assert(0 < ar.back().second && ar.back().second < W(4)*valscale*valscale);
    }
#else
    for (int j = 10; j < 56; ++j) {
        const U a = j == 10 ? 65536/6 : j*1024;
        ar.push_back({a, readwide()});
        assert(ar.back().second < W(4)*valscale*valscale);
    }
#endif
    std::vector<U> ex(saturate+1);
    for (U &v : ex) {
        std::cin >> v;
        assert(0 < v && v <= valscale);
    }
    std::vector<I> lnlo(max_n+1);
    for (I &v : lnlo) {
        std::cin >> v;
        assert(0 <= v && v <= 12*logscale);
    }
    U boxes = 0, blocks = 0, min_margin_million = 1000000;
    for (int l=1; l<=max_n; ) {
        int h=std::min(max_n, l+l/25);
        const int m=std::min(h,last_k);
        const I cap = std::min({I(h) * (lambda_scale/2), 800*lambda_scale,
                                400*lambda_scale + (640000*lambda_scale + l-1)/l});
        std::vector<U> mass(m+1);
        for (U &u : mass) {
            std::cin >> u;
            assert(0 < u && u <= valscale);
        }
        std::vector<I> g(m+1);
        for (int k=0;k<=m;++k) g[k]=k*lnlo[k]+(h-k)*lnlo[h-k];
        std::vector<U> dev(m+1);
        I lo=0, logp_lo=0, logq_lo;
        std::cin >> logq_lo;
        assert(0 <= logq_lo && logq_lo <= 12*logscale);
        for (I j=1; lo<cap; ++j) {
            const I hi=std::min(j*j,cap);
            I logp_hi, logq_hi;
            std::cin >> logp_hi >> logq_hi;
            assert(-12*logscale <= logp_hi && logp_hi <= 12*logscale);
            assert(-12*logscale <= logq_hi && logq_hi <= 12*logscale);
            const int first = std::min(m+1,int((lo+lambda_scale-1)/lambda_scale));
            const int past = std::min(m+1,int(hi/lambda_scale+1));
            for (int k=0;k<first;++k)
                dev[k]=std::max(I(0),g[k]-k*logp_lo-(h-k)*logq_lo);
            for (int k=first;k<past;++k) dev[k]=0;
            for (int k=past;k<=m;++k)
                dev[k]=std::max(I(0),g[k]-k*logp_hi-(h-k)*logq_hi);
            for (int ai=0; ai<int(ar.size()); ++ai) {
                const auto [a, lim] = ar[ai];
#ifdef KL_RESERVE_TAIL
                W sum = tail;
#else
                W sum = h > last_k ? tail : 0;
#endif
                for (int k=0;k<=m;++k) {
                    const U idx=std::min(U(saturate), U((W(a)*dev[k]) >> 46));
                    sum += W(mass[k])*ex[idx];
                }
                if (sum >= lim) {
                    std::cerr << "unclosed block " << l << ',' << h
                              << " lambda [" << lo << ',' << hi << "]/" << lambda_scale << " a-box " << ai << '\n';
                    return 1;
                }
                // Bound the certified margin below in units of one millionth.
                if (lim - sum < W(min_margin_million+1)*valscale*valscale/1000000)
                    min_margin_million=std::min(min_margin_million,
                                               U(((lim-sum)*1000000)>>80));
                ++boxes;
            }
            lo=hi;
            logp_lo=logp_hi;
            logq_lo=logq_hi;
        }
        ++blocks;
        l=h+1;
    }
    std::string extra;
    assert(!(std::cin >> extra));
    std::cout << blocks << " consecutive n blocks; " << boxes
              << " closed boxes; margin >= " << min_margin_million << "/1000000\n";
}
