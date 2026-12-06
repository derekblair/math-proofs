// Independent exact individualization/refinement isomorphism check.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <iomanip>
#include <string>
#include <unordered_set>
using Part=std::array<unsigned,22>;
using Mask=uint32_t;
struct Graph {
    int n;
    std::array<std::array<unsigned,3>,22> adj{};
    explicit Graph(const std::string& s):n(s.at(0)-63) {
        assert(n>=4&&n<=22&&n%2==0);
        int j=0;
        Part counts{};
        for(int v=1;v<n;++v) for(int u=0;u<v;++u,++j) {
            int c=s.at(1+j/6)-63;
            assert(0<=c&&c<64);
            if((c>>(5-j%6))&1) {
                adj[u].at(counts[u]++)=v; adj[v].at(counts[v]++)=u;
            }
        }
        assert(s.size()==size_t(1+(j+5)/6));
        for(int v=0;v<n;++v)assert(counts[v]==3);
        Mask S=1,E=1;
        while(E) {
            unsigned u=std::countr_zero(E); E &= E-1;
            for(auto v:adj[u])if(!(S&(1u<<v))){S|=1u<<v;E|=1u<<v;}
        }
        assert(std::popcount(S)==n);
    }
    int refine(Part& p) const{
        std::array<std::pair<unsigned,unsigned>,22> a{};
        while(true) {
            int old=0;
            unsigned Seen=0;
            for(int v=0;v<n;++v)Seen|=1u<<p[v];
            old=std::popcount(Seen);
            for(int v=0;v<n;++v) {
                std::array<unsigned,3> r={p[adj[v][0]],p[adj[v][1]],p[adj[v][2]]};
                std::sort(r.begin(),r.end());
                unsigned k=((p[v]<<15)|(r[0]<<10)|(r[1]<<5)|r[2]);
                a[v]={k,v};
            }
            std::sort(a.begin(),a.begin()+n);
            int m=1;
            p[a[0].second]=0;
            for(int v=1;v<n;++v){
                if(a[v].first!=a[v-1].first)++m;
                p[a[v].second]=m-1;
            }
            if(m==old)return m;
        }
    }
    std::string code(const Part&p) const {
        int n3=3*n;
        std::string out(n3,0);
        for(int i=0;i<n;++i) {
            std::array<unsigned,3> r={p[adj[i][0]],p[adj[i][1]],p[adj[i][2]]};
            std::sort(r.begin(),r.end());
            for(int j=0;j<3;++j) out[3*p[i]+j]=char(r[j]);
        }
        return out;
    }
    std::string canon(Part p) const {
        int m=refine(p);
        if(m==n)return code(p);
        Part sizes{};
        for(int v=0;v<n;++v)++sizes[p[v]];
        int j=-1;
        for(int i=0;i<m;++i)if(sizes[i]>1&&(j<0||sizes[i]<sizes[j]))j=i;
        assert(j>=0);
        std::string best;
        for(int v=0;v<n;++v) if(int(p[v])==j) {
            Part p2=p;p2[v]=n;
            auto c=canon(p2);
            if(best.empty()||c<best)best=c;
        }
        assert(!best.empty());
        return best;
    }
};
int main() {
    std::string s;
    std::unordered_set<std::string> keys;
    while(std::getline(std::cin,s)) {
        if(s.empty())continue;
        Graph g(s);
        if(!keys.insert(g.canon(Part{})).second) {
            std::cerr<<"duplicate isomorphism class "<<s<<'\n'; return 1;
        }
    }
    std::cout<<"pairwise non-isomorphic connected cubic graphs = "<<keys.size()<<'\n';
}
