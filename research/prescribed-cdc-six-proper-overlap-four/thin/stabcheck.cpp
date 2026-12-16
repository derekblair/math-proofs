#define main endpoint_program
#include "endpoints.cpp"
#undef main
int main(int argc,char**argv) {
 if(argc!=2)return 2;
 init();initC();
 ifstream in(argv[1]);
 F f;C c;uint64_t n=0,m=0,e=0;
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]) {
  for(int j=0;j<16;j++){int q;if(!(in>>q)||q<0||q>=18)return 3;c.a[j]=q;}
  ++n;
  for(int t=1;t<120;t++)if(tr(f,pl[t])==f){++m;if(cp(c,t)!=c)++e;}
 }
 cout<<n<<" rows, "<<m<<" label-stabilizer nonidentities, "<<e<<" unequal envelopes\n";
 return bool(e);
}
