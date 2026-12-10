#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <vector>
using I=std::int64_t; using A=std::array<int,9>; using V=std::vector<int>;
struct Tail { I mass=0,bad=0; };
using Dist=std::map<A,I>;
std::map<V,Tail> tail;
A p{};
V sizes, tags;
const A lo{11,11,11,10,10,10,9,9,9},hi{12,12,12,13,13,13,14,14,14};
std::vector<V> grouping;
std::map<V,std::vector<Dist>> memo;
std::vector<std::vector<A>> deterministic;
std::vector<std::vector<Dist> const*> randomGroups;
std::vector<Dist const*> laws;
V detPhases, randPhases;
I tests=0; bool fullPrefix=false;
int mod(int x){ return (x+9)%3; }
A add(A a,A const& b){for(int j=0;j<9;j++)a[j]+=b[j];return a;}
A profile(V const& types,V const& w){
    A a{};
    for(unsigned i=0;i<w.size();i++){
        int t=types[i],z=w[i];
        a[z]++; a[3+mod(z-t/3)]++; a[6+mod(z-t%3)]++;
    }
    return a;
}
std::vector<Dist> const& groupLaw(V const& g){
    V key,types;
    for(int t:g){key.push_back(tags[t]);key.push_back(sizes[t]);types.insert(types.end(),sizes[t],tags[t]);}
    auto f=memo.find(key);if(f!=memo.end())return f->second;
    auto n=(int)types.size();
    std::vector<Dist> z;
    for(int phase=0;phase<(n%3?3:1);phase++){
        V w;
        for(int j=0;j<3;j++)w.insert(w.end(),n/3+int(mod(j-phase)<n%3),j);
        Dist law;
        if(g.size()==1) law[profile(types,w)]=1;
        else do{++law[profile(types,w)];}while(std::next_permutation(w.begin(),w.end()));
        z.push_back(std::move(law));
    }
    return memo.emplace(key,std::move(z)).first->second;
}
I accepted(unsigned i,A const& a){
    if(i==laws.size()){
        for(int j=0;j<9;j++)if(a[j]<lo[j]||a[j]>hi[j])return 0;
        return 1;
    }
    I result=0;
    for(auto const& [x,m]:*laws[i])result+=m*accepted(i+1,add(a,x));
    return result;
}
I need=0, den=0, got=0;
bool chooseRandom(unsigned i,A const& a){
    if(i==randomGroups.size()){
        if(++tests>50000)return false;
        got=accepted(0,a);
        return got>=need;
    }
    for(unsigned phase=0;phase<randomGroups[i]->size();phase++){
        auto const& l=(*randomGroups[i])[phase];
        randPhases.push_back(phase);
        laws.push_back(&l);
        if(chooseRandom(i+1,a))return true;
        laws.pop_back();
        randPhases.pop_back();
        if(tests>50000)return false;
    }
    return false;
}
bool chooseDet(unsigned i,A const& a){
    if(i==deterministic.size())return chooseRandom(0,a);
    for(unsigned phase=0;phase<deterministic[i].size();phase++){
        auto const& opt=deterministic[i][phase];
        detPhases.push_back(phase);
        if(chooseDet(i+1,add(a,opt)))return true;
        detPhases.pop_back();
        if(tests>50000)return false;
    }
    return false;
}
bool certify(Tail t){
    deterministic.clear();randomGroups.clear();laws.clear();den=1; detPhases.clear();randPhases.clear();
    for(auto const& g:grouping){
        auto const& l=groupLaw(g);
        if(g.size()==1){
            std::vector<A> v;
            for(auto const& phase:l){assert(phase.size()==1);v.push_back(phase.begin()->first);}
            deterministic.push_back(std::move(v));
        }else{
            randomGroups.push_back(&l);
            I d=0; for(auto const& [a,n]:l.front())d+=n;
            den*=d;
        }
    }
    // Every leaf has exactly t.mass/den assignments on the unmerged groups.
    assert(t.mass%den==0);
    need=fullPrefix ? den : t.bad/(t.mass/den)+1;
    return chooseDet(0,A{});
}
bool group(V const& left,int slots){
    if(tests>50000)return false;
    if(left.empty()){
        V s; for(auto const& g:grouping){ int n=0;for(int u:g)n+=sizes[u];s.push_back(n); }
        std::sort(s.begin(),s.end());auto f=tail.find(s);
        return f!=tail.end()&&certify(f->second);
    }
    for(int m=0;m<(1<<(left.size()-1));m++){
        if(m&&!slots)break;
        V g{left[0]},rest;int n=sizes[left[0]];
        for(unsigned j=1;j<left.size();j++)
            if(m>>(j-1)&1){g.push_back(left[j]);n+=sizes[left[j]];}else rest.push_back(left[j]);
        if(m&&n>6)continue;
        grouping.push_back(g);
        if(group(rest,slots-int(m!=0)))return true;
        grouping.pop_back();
    }
    return false;
}

int main(int argc,char**argv){
    assert(argc==11); std::ifstream in(argv[1]);int kind;I mass,bad;int L;
    while(in>>kind>>mass>>bad>>L){
        V x(L);for(int& i:x)in>>i;
        if(kind==1)assert(tail.emplace(x,Tail{mass,bad}).second);
    }
    for(int i=0;i<9;i++)p[i]=std::stoi(argv[i+2]);
    const auto total=std::accumulate(p.begin(),p.end(),0);
    assert(total==34);
    for(int t=0;t<9;++t)if(p[t]){tags.push_back(t);sizes.push_back(p[t]);}
    const V ordinarySizes=sizes,ordinaryTags=tags;
    long long tried=0;
    for(unsigned q=0;q<ordinarySizes.size();q++)
    for(int cut=1;2*cut<=ordinarySizes[q];cut++){
        sizes=ordinarySizes;tags=ordinaryTags;
        sizes[q]=cut;sizes.push_back(ordinarySizes[q]-cut);tags.push_back(tags[q]);
        V alive(sizes.size());std::iota(alive.begin(),alive.end(),0);
        grouping.clear();tests=0;got=0;
        if(group(alive,2)){
            std::cout<<"covered prefix "<<got<<'/'<<den<<" threshold "<<need<<'/'<<den<<" profile";
            for(int x:p)std::cout<<' '<<x;
            std::cout<<" blocks";
            unsigned a=0,b=0;
            for(auto const& g:grouping){
                std::cout<<" [";
                for(int x:g)std::cout<<tags[x]<<":"<<sizes[x]<<",";
                std::cout<<(g.size()==1?detPhases[a++]:randPhases[b++])<<']';
            }
            std::cout<<'\n';
            return 0;
        }
        tried+=tests;
    }
    std::cout<<"not covered trials "<<tried<<'\n';
}
