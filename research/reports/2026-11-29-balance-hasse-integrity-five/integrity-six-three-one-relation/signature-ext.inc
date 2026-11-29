bool extend_only_new(vector<uint32_t>&dom){
 // The parent domains were already arc-consistent. Initially only arcs
 // incident to the newly added last variable need checking.
 const int k=dom.size();assert(k>0&&k<64&&k==(int)path.size());
 uint64_t todo=1ull<<(k-1);
 while(todo){
  int i=__builtin_ctzll(todo);todo&=todo-1;
  for(int j=0;j<k;j++)if(j!=i){
   int a=path[i],b=path[j],idx=rIndex[a*n+b];assert(idx>=0);
   auto &x=dom[i],&y=dom[j];auto x0=x,y0=y;auto &R=rel[idx];
   if(a<b)kernel(R.x,R.y,x,y);else kernel(R.y,R.x,x,y);
   if(!x||!y)return false;
   if(x0!=x)todo|=1ull<<i;
   if(y0!=y)todo|=1ull<<j;
  }
 }
 return true;
}
