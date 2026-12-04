#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <string>
#include <vector>
using I=std::int64_t; using A=std::array<int,9>; using V=std::vector<int>;
struct Tail { I mass=0,bad=0; };
using Dist=std::map<A,I>;
std::map<V,Tail> tail;
A p{}, based{};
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
    for(int t:g){key.push_back(t);key.push_back(p[t]);types.insert(types.end(),p[t],t);}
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
        V s; for(auto const& g:grouping){ int n=0;for(int u:g)n+=p[u];s.push_back(n); }
        std::sort(s.begin(),s.end());auto f=tail.find(s);
        return f!=tail.end()&&certify(f->second);
    }
    for(int m=0;m<(1<<(left.size()-1));m++){
        if(m&&!slots)break;
        V g{left[0]},rest;int n=p[left[0]];
        for(unsigned j=1;j<left.size();j++)
            if(m>>(j-1)&1){g.push_back(left[j]);n+=p[left[j]];}else rest.push_back(left[j]);
        if(m&&n>6)continue;
        grouping.push_back(g);
        if(group(rest,slots-int(m!=0)))return true;
        grouping.pop_back();
    }
    return false;
}
int main(int argc,char**argv){
    assert(argc==4||argc==5); fullPrefix=argc==5;
    std::ifstream in(argv[1]); int kind;I mass,bad;int L;
    std::vector<V> hard;
    while(in>>kind>>mass>>bad>>L){
        V s(L);for(int &n:s)in>>n;
        if(kind==1){assert(mass>bad);tail[s]={mass,bad};}else if(kind==0)hard.push_back(s);
    }
    std::mt19937 gen(849111);
    std::size_t i=std::stoul(argv[2]),step=std::stoul(argv[3]), good=0,count=0;
    for(;i<hard.size();i+=step) {
      auto const& s=hard[i]; V vals(9,0);
      std::copy(s.begin(),s.end(),vals.begin());gen.seed(849111+i);
      for(int j=0;j<2;j++){
        std::shuffle(vals.begin(),vals.end(),gen);
        std::copy(vals.begin(),vals.end(),p.begin());
        V alive;for(int t=0;t<9;t++)if(p[t])alive.push_back(t);
        grouping.clear();tests=0; got=0;
        bool ok=group(alive,2); ++count;good+=ok;
        std::cout<<i<<' '<<j<<' '<<ok<<" count "<<tests; if(!ok){std::cout<<" p"; for(int q:p)std::cout<<' '<<q;}
        if(ok) {
            std::cout<<" prefix "<<got<<'/'<<den<<" threshold "<<need<<'/'<<den<<" p";
            for(int x:p) std::cout<<' '<<x;
            std::cout<<" blocks";
            unsigned a=0,b=0;
            for(auto const& g:grouping){
                std::cout<<" ["; for(int x:g) std::cout<<x; std::cout<<":"<<(g.size()==1?detPhases[a++]:randPhases[b++])<<']';
            }
        }
        std::cout<<'\n'<<std::flush;
      }
    }
    std::cout<<"passed "<<good<<" of "<<count<<'\n';
}
