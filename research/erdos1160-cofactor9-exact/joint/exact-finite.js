"use strict";
const max=50, C=n=>n*(n-1)/2;
const bceil=n=>{let t=1,i=0;while(t<n){t*=2;i++;}return i;};
const lgs=new Proxy([], {get(_t,k){return bceil(Number(k));}});
let n2=Array.from({length:max+1},(_,R)=>new Int32Array((max-R+1)**2));
let mapRows=0, fRows=0;
for(let R=1;R<=max;R++)for(let W=0;W<=max-R;W++)for(let V=0;V<=Math.min(R,W);V++){
 let n=C(R)*W;
 for(let f=1;2*f<V;f++){
  const p=W-V+2*f;
  
  n=Math.min(n,C(R)*p+C(Math.ceil(R/f))*(p*(W-p)+2)); fRows++;
 }
 n2[R][W*(max-R+1)+V]=n; mapRows++;
}
let rank=Array.from({length:max+1},()=>new Int32Array(max+1)),G=[];
let baseRows=0;
for(let m=1;m<=max;m++){
 const records=(BigInt(m)**BigInt(2*m+2)-1n).toString(2).length+4*m-1;
 let all=m-1;
 for(let R=1;R<=m;R++){
  let best=m-1;
  for(let W=0;W<=m-R;W++){
   const Z=m-R-W;
   const powers=Math.floor((2*m*m-R*R-W*W)/4);
   for(let V=0;V<=Math.min(R,W);V++){
    const E=n2[R][W*(max-R+1)+V]+C(R)*Z+((V+1)*W-C(V))*Z+(V+1)*Z*(Z+1)/2+powers+records;
    if(E>best)best=E; baseRows++;
   }
  }
  rank[m][R]=best+1; if(best>all)all=best;
 }
 G[m]=all+1;
}
G[0]=0;


const up=(x,d)=>{if(!Number.isSafeInteger(x)||x<0)throw Error("bad integer");return Math.floor((x+d-1)/d);};

const pow=x=>{if(!Number.isSafeInteger(x)||x<0)throw Error('power '+x);return 1n<<BigInt(x);};
const gcache=new Map(),gauss=(n,k)=>{
 if(k>n)return 0n;
 let key=n+','+k; if(gcache.has(key))return gcache.get(key);
 let a=1n,b=1n; for(let j=0;j<k;j++){a*=pow(n)-pow(j);b*=pow(k)-pow(j);}
 const v=a/b;if(a%b)throw Error('Gaussian');gcache.set(key,v);return v;
};
const glcache=new Map(),gl=d=>{
 if(glcache.has(d))return glcache.get(d);
 let g=1n;for(let j=0;j<d;j++)g*=pow(d)-pow(j);glcache.set(d,g);return g;
};
const altcache=new Map(),altorb=(d,R)=>{
 let key=d+','+R;if(altcache.has(key))return altcache.get(key);
 let a=1n,b=pow(R*R);for(let i=0;i<2*R;i++)a*=pow(d)-pow(i);
 for(let j=1;j<=R;j++)b*=pow(2*j)-1n;
 const v=a/b;if(a%b)throw Error('alternating orbit');altcache.set(key,v);return v;
};
const goodcache=new Map(),goodExact=(d,ell,x)=>{
 let key=d+','+ell+','+x;if(goodcache.has(key))return goodcache.get(key);
 const n=d*(d+1)/2;
 const ans=pow(ell*n)-(pow(ell)-1n)*pow((ell-1)*n+x)-(pow(d)-1n)*(1n+(pow(ell)-1n)*(pow(d-1)-1n))*pow(ell*(n-d+1));
 goodcache.set(key,ans);return ans;
};
const wc=new Map();
function W(d,j,l,M,z){
 const key=[d,j,l,M,z].join(',');if(wc.has(key))return wc.get(key);
 const raw=(j,M)=>pow(j*M+d*C(j)+z*(M+d*j));
 let v=raw(j,M),h=d-l,P=l*(l+1)/2;
 if(j && l && M>=P+l*h){
   let t=BigInt(3*(Math.floor(l/2)+1))*pow(M-P)*raw(j-1,M);
   let a=0n;for(let r=0;r<=Math.min(h,l);r++)a+=gauss(h,r)*W(d,j-1,l-r,M+(r?h:d),z);
   let v2=t+pow(M-P-l*h)*a;if(v2<v)v=v2;
 }
 wc.set(key,v);return v;
}
const clog=x=>x<=1n?0:(x-1n).toString(2).length;
const caps={"8":{"2":44,"4":40,"6":38,"8":19},"9":{"2":63,"4":51,"6":55,"8":40},"10":{"2":87,"4":66,"6":73,"8":66,"10":34},"11":{"2":118,"4":87,"6":91,"8":92,"10":65},"12":{"2":153,"4":113,"6":110,"8":119,"10":102,"12":57},"13":{"2":192,"4":146,"6":131,"8":146,"10":140,"12":100},"14":{"2":241,"4":185,"6":159,"8":173,"10":178,"12":151,"14":88},"15":{"2":315,"4":229,"6":195,"8":200,"10":216,"12":201,"14":145},"16":{"2":386,"4":279,"6":238,"8":229,"10":253,"12":251,"14":212,"16":131},"17":{"2":469,"4":352,"6":287,"8":267,"10":291,"12":301,"14":277,"16":204},"18":{"2":562,"4":426,"6":342,"8":315,"10":329,"12":351,"14":341,"16":289,"18":184},"19":{"2":668,"4":511,"6":418,"8":369,"10":368,"12":401,"14":405,"16":368,"18":275},"20":{"2":786,"4":607,"6":497,"8":434,"10":418,"12":452,"14":470,"16":447,"18":380,"20":253},"21":{"2":918,"4":716,"6":586,"8":509,"10":479,"12":502,"14":534},"22":{"2":1065,"4":836,"6":686,"8":593,"10":548,"12":554,"14":598,"16":608},"23":{"2":1226,"4":971,"6":799,"8":687,"10":627,"12":618,"14":663,"16":689},"24":{"2":1402,"4":1118,"6":923,"8":793,"10":717,"12":692,"14":727,"16":770},"25":{"2":1596,"4":1283,"6":1063,"8":909,"10":817,"12":777,"14":794},"26":{"2":1807,"4":1461,"6":1215,"8":1041,"10":930,"12":876,"14":872},"27":{"2":2035,"4":1658,"6":1385,"8":1184,"10":1054,"12":985,"14":963},"28":{"2":2283,"4":1871,"6":1567,"8":1343,"10":1193,"12":1105,"14":1069}};
const small=[1,1,2,5,14,51,267,2328,56092,10494213,49487367289].map(x=>clog(BigInt(x)));
let bad=[],good=[],details=[],min=Infinity;
for(let a=8;a<=max;a++){
 const target=a+4,l=(target+[3,2,1][target%3])/3,d=target-l;
 const S=l*d*(d+1)/2-d*d-l*l-1,L=lgs[a+2],share=BigInt(a+2),supply=goodExact(d,l,0)/(gl(d)*gl(l));
 if(!(2*target-1-d*l<=-2 && l-d*(d+1)/2<=-2))throw Error('clean support');
 let M=-1,pt,sumAll=0n;
 for(let m=0;m<=a;m+=2){
  const c=a-m;
  const mov=up(8*c*m*m+m**3+2*m*m,32);
  const di=(c*c+m*m+c*m);
  const log=a+m+10*lgs[a+1]+3*c+5;
  const raw=up(c*c*(c+1),8)+mov+di+log;
  const abs=Math.min(G[c],small[c]??Infinity)+c*c+mov+di+log;
  const ell=m+4,r=m/2,b=c,beta=m*m/4-m/2,j=Math.min(b,beta);
  let unf=-1,N=0,unSum=0n;
  for(let d=0;d<=b;d++){
   if((d===0)!==(b===0))continue;
   const n=d*(d+1)/2,f=b-d;
   const mark=m===2?b+2*d+2:m?r*r*b+j*b+(beta+4)*d+up(m**3+2*m*m,32)+2*j+2*m+5*lgs[a+1]+5:4*d;
   const Y=ell*n-2*ell*f-d*d-ell*ell-3;
   if(n-f>=ell+2&&(d-2)*(ell-2)>=5&&Y>=mark+L)continue;
   let by=Math.min(b?rank[b][d]:0,small[b]??Infinity);
   if(m<=2 && b && a<=100){
     let B=-Infinity,count=0,cellSum=0n;
     for(let x=(f?1:0);x<=Math.min(f,n);x++)for(let z=0;z<=f;z++)for(let R=0;R<=(a<=57&&x?Math.floor(d/2):0);R++){
       const alt=R*(2*d-2*R-1);
       const orbitLB=x && a<=57?(R?alt-2:d-1):0;
       const saving=Math.max(0,orbitLB-x);
       const gd=ell*n-1-(d*d+ell*ell+ell*z+ell*x+2-saving);
       if(a<=50){
         if(R===0 && x>d)continue;
         let AA=gl(d);
         if(x){const BB=R?AA*(pow(x)-1n)/altorb(d,R):AA/gauss(d,x);if(BB<AA)AA=BB;}
         if(AA*gl(ell)*gauss(z+ell,ell)*pow(ell*x+mark)*share<=goodExact(d,ell,x))continue;
       }else if(n-x>=ell+2 && (d-2)*(ell-2)>=5 && gd>=mark+L)continue;
       const v=f-x,j=f-z;
       const cap=a>57?n:(R?Math.min(n,d+lgs[R+1]+2+alt):d);
       if(x>cap)continue;
       const UF=a>50?x*(cap-x)+2:Math.min(x*(cap-x)+2,R?((x-1)*(cap-x)+4):0);
       const Cx=UF+v*(n+Math.min(C(x),d*x))+d*C(v);
       let Zq=(j?(R===0&&a<=50?0:lgs[3*(Math.floor(d/2)+1)])+(j-1)*n+d*C(j-1):0)+z*(n+d*Math.max(0,j-1));
       if(j && a<=50 && Math.min(by,Cx,Zq)>=S-2*L-mark-25){
         const ell0=Math.max(0,d-2*R-1);Zq=Math.min(Zq,clog(BigInt(R?3*(R+1):1)*W(d,j-1,ell0,n,z)));
       }
       B=Math.max(B,Math.min(by,Cx,Zq));count++;if(a<=50)cellSum+=pow(Math.min(by,Cx,Zq));
     }
     by=count?(a<=50?clog(cellSum):B+lgs[count]):-Infinity;
   }
   if(by>-Infinity){unf=Math.max(unf,by+mark);N++;unSum+=pow(by+mark);}

  }
  unf=N?clog(unSum):-Infinity;
  const E=m?Math.min(raw,abs,unf,caps[a]?.[m]??Infinity):unf;if(E>-Infinity)sumAll+=pow(E);
  if(E>M){M=E;pt=[m,raw,abs,unf];}
 }
 const margin=clog(supply)-clog(sumAll*share);
 min=Math.min(min,margin);
 if(sumAll*share<supply)good.push(a);else {bad.push(a);details.push([a,margin,pt]);}
}
console.log(JSON.stringify({bad,minimum:min,exponents:good.length,first:good[0],mapRows,fRows,baseRows}));
if(bad.length)throw Error('small residual '+JSON.stringify([bad,details]));
console.log('E9 exact finite 8..50 PASS');
