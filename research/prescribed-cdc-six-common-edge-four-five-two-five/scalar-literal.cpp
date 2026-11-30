#define FG_RICH_LIBRARY
#include "FH-rich.cpp"
#include "VerticalBridge.h"
int main(int argc,char**argv){
 if(argc!=2)return 2;init();initC();initGB();
 for(int n:{2,4}){
  auto raw=load(n,argv[1]);int shape=(1<<n)-1;
  uint64_t checks=0;
  for(Part p:raw)for(int j=0;j<n;j++){
   unsigned q=0;
   for(U f=p.f;f;f&=f-1)
    q|=1u<<component(packed(shape,countr_zero(f),true),j);
   if((q&12)!=12)return 4;
   ++checks;
  }
  cout<<"supported mark B/C exact row checks "<<n<<" "<<checks<<endl;
 }
}
