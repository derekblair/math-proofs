// For a fixed opposite endpoint, pretabulate available five-arm loads for
// every literal four-arm load, including the old-five tau conjugate.
array<F,64> inverse_atoms(End const&R){
 array<F,64> a{};
 for(unsigned w=0;w<64;w++){
  int t=packed(15,w,true);
  for(int q=0;q<256;q++){
   int z=phi[q]^t;
   if((R.f[z>>6]>>(z&63))&1u){a[w].set(q);a[w].set(tau[q]);}
  }
 }
 return a;
}
F bad_from_atoms(array<F,64> const&a,Part const&small){
 F w{};for(U f=small.f;f;f&=f-1)w.add(a[countr_zero(f)]);
 for(auto&x:w.b)x=~x;
 return w;
}
