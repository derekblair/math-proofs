#define main solver_main
#include "rank7-generic-projection-row9-compact.cpp"
#undef main
#include <random>
int main(){
 std::mt19937 rng(67173);
 size_t tests=0;
 for(int t=0;t<64;t++){
  CompactBank b;
  V a;
  if(t) a={0,0xffff,0x10000,0x7fffffff,0x80000000,0xfffffffe,0xffffffff};
  for(unsigned i=0;i<unsigned(100*t);i++)a.push_back(rng());
  Set ref(a.begin(),a.end());b.set(a);
  assert(b.size()==ref.size()&&b.empty()==ref.empty());
  for(U x:ref){assert(b.contains(x));++tests;}
  for(unsigned i=0;i<10000;i++){U x=rng();assert(b.contains(x)==ref.contains(x));++tests;}
 }
 printf("%zu exact compact-bank membership checks passed\n",tests);
}
