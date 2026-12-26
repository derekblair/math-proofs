#!/usr/bin/env python3
"""Cover projected double directions by hyperplanes derived from known sites."""
import sys
p=sys.stdin.read()
a="bool directionalMinimum=false;"
assert p.count(a)==1
p=p.replace(a,a+r'''
bool sixSupportHyperplanes=false;
int activeDoubleNormal=0;
''')
a="    localMinimum=max(localMinimum,pairs+TOTAL-k<2?12:9);"
assert p.count(a)==1
p=p.replace(a,r'''
    const bool outside = activeDoubleNormal&&chi(activeDoubleNormal,d)<0;
    localMinimum=max(localMinimum,(outside||pairs+TOTAL-k<2)?12:9);
''')
a="   if(meanScreen(sigma,q,C,up,p,smallpaired)){"
assert p.count(a)==1
p=p.replace(a,r'''
   auto feasibleByHyperplanes=[&](){
    if(!sixSupportHyperplanes||(k!=4&&k!=6))return meanScreen(sigma,q,C,up,p,smallpaired);
    assert(TOTAL==9&&SIZ==12&&cap==0&&directionalMinimum&&C.size()==size_t(k));
    vector<int> normals;
    for(int n=1;n<128;n++){
     bool ok=true;
     for(int x:C)if(chi(x^C.front(),n)<0){ok=false;break;}
     if(ok)normals.push_back(n);
    }
    const int supportRank=7-int(bit_width(unsigned(normals.size()+1)))+1;
    assert((1u<<(7-supportRank))==normals.size()+1);
    if(supportRank+TOTAL-k-1>6)return meanScreen(sigma,q,C,up,p,smallpaired);
    bool pass=false;
    for(int n:normals){
     bool ok=true;
     for(int d:requiredDoublePairs)if(chi(d,n)<0){ok=false;break;}
     if(!ok)continue;
     activeDoubleNormal=n;
     pass=meanScreen(sigma,q,C,up,p,smallpaired);
     if(pass)break;
    }
    activeDoubleNormal=0;
    return pass;
   };
   if(feasibleByHyperplanes()){
''')
a=' directionalMinimum=getenv("R9_DIRECTIONAL_MINIMUM")!=nullptr;'
assert p.count(a)==1
p=p.replace(a,a+r'''
 sixSupportHyperplanes=getenv("R9_SUPPORT_HYPERPLANES")!=nullptr;
 if(sixSupportHyperplanes)assert(directionalMinimum);
''')
sys.stdout.write(p)
