#include <algorithm>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <set>
#include <vector>

struct Record { double ratio=0, q=0, a=0; int n=0, side=0; };
double ldev(int k, double q) {
  return k ? k*log(k/q)-k+q : q;
}
int main(){
  std::vector<int> N;
  for (int n=1;n<=80;n++) N.push_back(n);
  for(int n : {96,128,160,192,256,384,512,768,1024,1536,2048,3072,4096,5599,8192,16384}) N.push_back(n);
  std::set<double> rates;
  for (int i=1;i<20;i++) rates.insert(i/20.);
  for (int i=1;i<=28;i+=2){rates.insert(ldexp(1.,-i));rates.insert(1-ldexp(1.,-i));}
  for (int i=2;i<=8;i++) rates.insert(exp(-i-.35));
  std::vector<Record> global[2];
  long long checked=0;
  #pragma omp parallel for schedule(dynamic)
  for (int j=0;j<(int)N.size();j++){
    int n=N[j]; std::vector<double> mode(n+1),d(n+1);
    for(int k=0;k<=n;k++) {
      double w=lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1);
      if(k)w+=k*log(k/double(n));
      if(k!=n)w+=(n-k)*log((n-k)/double(n));
      mode[k]=exp(w);
    }
    std::set<double> P;
    for(int i=1;i<=55;i++){P.insert(i/110.);P.insert(.5*exp(-i*.48));}
    for(int i=1;i<=64;i++){ double p=i/8./n; if(p<=.5)P.insert(p);}
    for(int i=1;i<=14;i++){ double p=pow(2.,-i)/n; if(p<=.5)P.insert(p);}
    Record local[2];
    for(double p:P) {
      double q=n*p;
      for(int k=0;k<=n;k++)d[k]=std::max(0.,ldev(k,q)+ldev(n-k,n-q));
      for(double a:rates){
        double b=1-a,den=b/(sqrt(a)*(1+sqrt(a))), sums[2]={0,0};
        for(int k=0;k<=n;k++) {
          if(a*d[k]>45)continue;
          double e=mode[k]*exp(-a*d[k])*(-expm1(-b*d[k]));
          if(k>q) sums[0]+=e;
          if(k<q) sums[1]+=e;
        }
        for(int side=0;side<2;side++){
          double ratio=sums[side]/den;
          if (ratio>local[side].ratio) local[side]={ratio,q,a,n,side};
        }
      }
    }
    #pragma omp critical
    {
      checked+=2*P.size()*rates.size();
      for(int s=0;s<2;s++) global[s].push_back(local[s]);
    }
  }
  std::cout<<"cases "<<checked<<"\n"<<std::setprecision(17);
  for(int side=0;side<2;side++) {
    auto v=global[side]; std::sort(v.begin(),v.end(),[](auto a,auto b){return a.ratio>b.ratio;});
    for(auto x:v)std::cout<<x.side<<" "<<x.n<<" "<<x.q<<" "<<x.a<<" "<<x.ratio<<"\n";
  }
}
