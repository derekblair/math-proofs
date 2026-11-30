#pragma once
// Adjacency lists of the same physical equality table, retaining both
// endpoint palette orientations and all many-to-one inverse contacts.
struct SparseMatch {
 std::array<std::array<std::vector<uint16_t>,256>,2> by_known;
 explicit SparseMatch(Match const&M){
  for(int a=0;a<16;a++)for(int b=0;b<16;b++)for(int q=0;q<256;q++){
   int code=(a*16+b)<<8;
   for(int p:M[a][b][q])if(p>=0){
    by_known[0][q].push_back(code|p);
    by_known[1][p].push_back(code|q);
   }
  }
  for(auto& side:by_known)for(auto& L:side){
   std::sort(L.begin(),L.end());L.erase(std::unique(L.begin(),L.end()),L.end());
  }
 }
 Atom atoms(F known,int side) const {
  Atom A{};
  each(known,[&](int f){
   for(uint16_t z:by_known[side][f]){
    int v=z&255;
    F &u=A[z>>12][z>>8&15];
    u.set(v);u.set(tau[v]);
   }
  });
  return A;
 }
};
