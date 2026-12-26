"use strict";
const max=26, C=n=>n*(n-1)/2;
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
const small=[1,1,2,5,14,51,267,2328,56092,10494213,49487367289].map(x=>clog(BigInt(x)));
function cap(a,m){let A=0n;
 for(const [dims,Ts] of [[ [2,3,3,6,6],[[0,0,1],[1,1,3],[2,2,1]] ],[[2,3,3],[[0,0,1],[1,1,1]]]]){
 const HH=(M,i=0)=>{if(i===dims.length)return BigInt(M===0);let f=0n;for(let v=0;v<=M;v+=dims[i])f+=HH(M-v,i+1);return f;};
 const ww=new Map(), TT=(x,M)=>{if(x<0||M<0)return 0n;if(!M)return 1n;const k=x+','+M;if(ww.has(k))return ww.get(k);let z=TT(x-1,M);for(let t of dims)z+=TT(x,M-t);ww.set(k,z);return z;};
 for(let [j,g,ways] of Ts){const c=a-m-j,rel=g*(g+1)/2;if(c<0)continue;
 for(let s=0;s<=c;s++)for(let M0=2;M0<=m;M0++){const x=c-s,M1=m-M0,v=M1*(M1-2);
 const shape=HH(M0)*TT(x,M1);if(!shape)continue;
 const mix=Math.floor((x*(M0*M0+2*M0*M1+2*M1)+s*(2*M0*M1+v))/4);
 const mov=Math.floor((M0*M0*M1+M0*v)/6+(2*M0*M1+2*v)/8);
 const pure=Math.floor(s*x*c/2);
 let fix=1n;
 if(g===1){fix=0n;for(let t=0;t<=Math.floor(s/2);t++)fix+=gauss(s,t)*gauss(s-t,t)*gl(t);}
 if(g===2)fix=BigInt(Math.floor(s/2)+1)*gl(s);
 const sign=Math.min(Math.floor(g*M0*M0/2),Math.ceil(g*(M0*M0+6*M0)/4))+Math.floor(g*M0*(x+M1)/2);
 A+=BigInt(ways)*shape*fix*pow(mix+mov+pure+sign+rel*c+g*s*x);
 }}
 }
 return clog(A);
}
let bad=[],good=[],details=[],min=Infinity;
for(let a=7;a<=24;a++){
 const target=a+5,l=(target+[3,2,1][target%3])/3,d=target-l;
 const S=l*d*(d+1)/2-d*d-l*l-1,L=lgs[2*(a+4)],share=BigInt(2*(a+4)),supply=goodExact(d,l,0)/(gl(d)*gl(l));
 if(!(2*target-1-d*l<=-2 && l-d*(d+1)/2<=-2))throw Error('clean support');
 let M=-1,pt,sumAll=0n;
 for(let m=0;m<=a;m+=m?1:2){
  const c=a-m;
  const mov=up(6*c*m*m+m**3+6*m*m,24);
  const di=5*c*c+3*m*m+3*c*m;
  const log=a+3*m+2*lgs[a+1]+22*c+60;
  const raw=up(c*c*(c+1),8)+mov+di+log;
  const abs=Math.min(G[c],small[c]??Infinity)+c*c+mov+di+log;
  const ell=m+5,r=m/2,b=c,beta=m*m/4-m/2,j=Math.min(b,beta);
  let unf=-1,N=0,unSum=0n;
  for(let d=0;d<=b;d++){
   if((d===0)!==(b===0))continue;
   const n=d*(d+1)/2,f=b-d;
   const mark=Math.ceil(m===3?2*d+4:m===2?b+2*d+3:m?r*r*b+j*b+(beta+5)*d+up(m**3+6*m*m,24)+2*j+3*m+5*lgs[a+1]+20:2*d+1);
   const Y=ell*n-2*ell*f-d*d-ell*ell-3;
   if(n-f>=ell+2&&(d-2)*(ell-2)>=5&&Y>=mark+L)continue;
   let by=Math.min(b?rank[b][d]:0,small[b]??Infinity);
   if(b && a<=100){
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
  const E=m?Math.min(raw,abs,unf,cap(a,m)):unf;if(E>-Infinity)sumAll+=pow(E);
  if(E>M){M=E;pt=[m,raw,abs,unf];}
 }
 const margin=clog(supply)-clog(sumAll*share);
 min=Math.min(min,margin);
 if(sumAll*share<supply)good.push(a);else {bad.push(a);details.push([a,margin,pt]);}
}
console.log(JSON.stringify({bad,minimum:min,exponents:good.length,first:good[0],mapRows,fRows,baseRows}));
if(bad.length)throw Error('normal small residual '+JSON.stringify([bad,details]));
console.log('soluble21 tiny 7..24 PASS');
