#pragma once
// Assumes pm/ pl / cp initialized. This traverses exactly one representative
// from each right coset of the stabilizer, then checks all maps inside the coset.
struct OrbitCaps {
 std::vector<int> subgroup,representatives;
 std::vector<std::vector<int>> cosets;
 static int composition(int q,int p){
  for(int t=0;t<120;t++){
   bool yes=true;for(int j=0;j<5;j++)yes&=pm[t][1<<j]==pm[q][pm[p][1<<j]];
   if(yes)return t;
  }
  abort();
 }
 explicit OrbitCaps(std::vector<int>S):subgroup(std::move(S)){
  if(subgroup.empty())abort();
  std::set<int> H(subgroup.begin(),subgroup.end());
  if(H.size()!=subgroup.size())abort();
  for(int p:subgroup)for(int q:subgroup)if(!H.contains(composition(p,q)))abort();
  std::array<bool,120> seen{};
  for(int p=0;p<120;p++)if(!seen[p]){
   representatives.push_back(p);cosets.emplace_back();
   for(int q:subgroup){
    int z=composition(q,p);if(seen[z])abort();seen[z]=true;cosets.back().push_back(z);
   }
  }
  if(representatives.size()*subgroup.size()!=120)abort();
 }
 void addCaps(F f,C const&c,std::unordered_map<F,C,Hash>&N)const{
  for(auto const& T:cosets){
   F best=full;std::array<int,120>save{};int k=0;
   for(int t:T){
    F x=tr(f,pl[t]);
    if(x<best){best=x;k=0;}
    if(x==best)save[k++]=t;
   }
   for(int i=0;i<k;i++)raise(N[best],cp(c,save[i]));
  }
 }
 void slow(F f,C const&c,std::unordered_map<F,C,Hash>&N)const{
  for(int p=0;p<120;p++){
   F x=tr(f,pl[p]),best=x;
   for(int q:subgroup)best=min(best,tr(x,pl[q]));
   C d=cp(c,p);
   for(int q:subgroup)if(tr(x,pl[q])==best)raise(N[best],cp(d,q));
  }
 }
};
