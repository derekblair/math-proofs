#define BACKCUT_LIBRARY
#include "bkc_support.cpp"
int main() {
 initC();initDemand();
 for(int i=0;i<18;i++)for(int j=0;j<18;j++)
  cout<<i<<" "<<j<<" "<<pull[i][j]<<" "<<andDem[i][j]<<" "<<verify[i][j]<<"\n";
}
