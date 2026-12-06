#define main original_main
#include "factor_search.cpp"
#undef main
int main(){
 Gate G;
 int agreed=0;
 while(true){
   Gate::Key k;
   if(!(cin>>k.data[0]))break;
   for(unsigned &x:k.data)if(&x!=&k.data[0])cin>>x;
   assert(cin&&G.solve(k));
   k.data[0]=k.data[1]; // A point-count imbalance forbids an exact resolution.
   assert(!G.solve(k));
   agreed++;
 }
 assert(agreed==3);
 cout<<"PASS three positive Kirkman tangent catalogs and three exact negative point-imbalance mutations\n";
}
