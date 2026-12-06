#define main other
#include "replace.cpp"
#undef main
#include <array>
#include <set>
using G=std::array<U,52>;
int main(){
G g{};for(auto& x:g){unsigned long long p;assert(scanf("%llu",&p)==1);x=p;}
std::vector<G> todo{g};std::set<G> seen{g};
for(size_t i=0;i<todo.size()&&i<256;i++){
 g=todo[i];std::copy(g.begin(),g.end(),a);S[11].clear();sets(full,11,0,11);N.clear();gen(full,0,S[11]);
 if(!N.empty()){
  for(auto x:g)printf("%llu\n",(unsigned long long)x);printf("N=%llu\n",(unsigned long long)N[0]);return 0;
 }
 for(int u=0;u<52;++u){
  U bit=U(1)<<u;std::vector<U> R;for(U q:S[11])if(!(q&bit))R.push_back(q);
  N.clear();gen(full^bit,0,R);
  for(U z:N){if(z==g[u])continue;G h=g;h[u]=z;
   for(int v=0;v<52;++v)if(v!=u)h[v]=(h[v]&~bit)|((z>>v&1)?bit:0);
   if(seen.insert(h).second)todo.push_back(std::move(h));
  }
 }
 if((i&15)==15)fprintf(stderr,"searched=%zu, found=%zu\n",i+1,todo.size());
}
printf("NO: at most 256 processed, %zu graphs discovered\n",todo.size());
}
