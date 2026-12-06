#define main main_census
#include "relaxed.cpp"
#undef main
#include <cassert>
#include <unordered_set>
using Sets=unordered_set<F,Hash>;
int main(){
 init();initC();
 unordered_map<F,Sets,Hash> largeFor;
 Sets canonicalBig,allBig;
 size_t input=0,sides=0;
 ifstream d("RELAXED-GHOSTS.txt");assert(d);
 F x,y;unsigned q;
 while(d>>hex>>x.b[0]>>x.b[1]>>x.b[2]>>x.b[3]>>y.b[0]>>y.b[1]>>y.b[2]>>y.b[3]){
  for(int i=0;i<32;i++)d>>q;
  assert(bool(rich(x))!=bool(rich(y)));
  if(!rich(x))swap(x,y);
  assert(x.size()>=188);
  if(y.size()>8)canonicalBig.insert(canon(y));
  for(int p=0;p<120;p++){
   auto a=tr(y,pl[p]),b=tr(x,pl[p]);
   if(a.size()>8)allBig.insert(a);
   sides+=largeFor[a].insert(b).second;
  }
  input++;
 }
 assert(input==28&&canonicalBig.size()==2);
 size_t triples=0,etc=0,solutions=0;
 for(auto a:canonicalBig)for(auto b:allBig)
 for(auto const &[c,oppositeC]:largeFor){
  triples++;
  if(!oppositeC.contains(combine(a,b)))continue;
  auto &oppositeA=largeFor.at(a);
  if(!oppositeA.contains(combine(b,c)))continue;
  etc++;
  if(!largeFor.at(b).contains(combine(a,c)))continue;
  solutions++;
 }
 cout<<"literal split rows "<<input<<" labeled split pairs "<<sides
     <<" labeled thin arms "<<largeFor.size()<<" labeled exceptional arms "<<allBig.size()<<"\n";
 cout<<"triples "<<triples<<" passed first two rotations "<<etc
     <<" passed all rotations "<<solutions<<"\n";
 return solutions?1:0;
}
