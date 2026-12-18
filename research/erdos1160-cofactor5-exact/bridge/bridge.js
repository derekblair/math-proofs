"use strict";
const max=75, C=n=>n*(n-1)/2;
const bceil=n=>{let t=1,i=0;while(t<n){t*=2;i++;}return i;};
const lgs=Array.from({length:(max+1)**3+2},(_,i)=>bceil(i));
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
let bad=[],good=[],details=[],min=Infinity,limiting;
for(let a=12;a<=52;a++){
 const target=a+3,l=(target+[3,2,1][target%3])/3,d=target-l;
 const share=BigInt(Math.floor(a/4)+2), L=clog(share);
 const S=l*d*(d+1)/2-d*d-l*l-1, supply=goodExact(d,l,0)/(gl(d)*gl(l));
 let M=-1,pt, sumAll=0n;
 for(let m=0;m<=a;m+=4){
  const c=a-m;
  const mov=up(4*c*m*m+m**3+8*m*m,32);
  const di=up(12*c*c+3*m*m+4*c*m,16);
  const log=a+7*lgs[a+1]+12+c;
  const raw=up(c*c*(c+1),8)+mov+di+log;
  const abs=G[c]+c*c+mov+di+log;
  const ell=m+3,r=m/4,b=c,beta=2*r*(r-1),j=Math.min(b,beta);
  let unf=-1,N=0,worstD, unfSum=0n;
  for(let d=0;d<=b;d++){
   if((d===0)!==(b===0))continue;
   const n=d*(d+1)/2,f=b-d;
   const mark=m===4?2*b+Math.min(b,2*d):m?r*r*2*b+j*b+(beta+2)*d+up(m**3,32)+m*m/4+2*j+2*r+5*lgs[a+1]+2:Math.min(a,2*d);
   const Y=ell*n-2*ell*f-d*d-ell*ell-3;
   if(n-f>=ell+2&&(d-2)*(ell-2)>=5&&Y>=mark+L)continue;
   let by= (b?rank[b][d]:0);
   if(m<=4 && b){
     let B=-Infinity,count=0,worstCell, cellSum=0n;
     for(let x=(f?1:0);x<=Math.min(f,n);x++)for(let z=0;z<=f;z++)for(let R=0;R<=(x?Math.floor(d/2):0);R++)for(let kk=(m? -1:1);kk<=(m?-1:x);kk++){
       if(!m && (kk>d || (R===0)!==(x===kk)))continue;
       const p=x-kk, cellMark=m?pow(mark):pow(d)*(pow(kk)-1n);
       const alt=R*(2*d-2*R-1);
       const orbitLB=x?(R?alt-2:d-1):0;
       const saving=R?Math.max(0,orbitLB-x):x*(d-x);
       const gd=ell*n-1-(d*d+ell*ell+ell*z+ell*x+2-saving);
       if(R===0 && x>d)continue;
       let A=gl(d);
       if(x){const B=R?A*(pow(x)-1n)/altorb(d,R):A/gauss(d,x);if(B<A)A=B;}
       if(!m){
         const D=gauss(d,kk); if(A>gl(d)/D)A=gl(d)/D;
         if(R===1){
           let orbit=p===1?gauss(d,2):gauss(d,p+1)*(pow(p+1)-1n);
           if(p===3){const cl=gauss(d,3);if(cl && (!orbit||cl<orbit))orbit=cl;}
           if(!orbit)continue;
           if(A>gl(d)/orbit)A=gl(d)/orbit;
         }
       }
       if(A*gl(ell)*gauss(z+ell,ell)*pow(ell*x)*cellMark*share<=goodExact(d,ell,x))continue;
       const v=f-x,j=f-z;
       const cap=(R?Math.min(n,d+lgs[R+1]+2+alt):d);
       if(x>cap)continue;
       const NC=R?((x-1)*(cap-x)+4):0;
       let UF=Math.min(x*(cap-x)+2,NC);
       if(!m){
        let Lp=1n;for(let q=1;q<=R;q++)Lp+=altorb(d,q);
        let bases=1n;for(let i=0;i<p;i++){bases*=Lp-pow(i);if(bases<=0n)break;}
        if(bases<=0n)continue;
        let flags=bases/gl(p);
        if(R===1){
          let Pn=p===1?gauss(d,2):(pow(d)-1n)*gauss(d-1,p);
          if(p===3)Pn+=gauss(d,3);
          if(Pn<flags)flags=Pn;
        }
        if(flags<=0n)continue;
        UF=Math.min(UF,clog(flags)+p*(d-kk));
       }
       const Cx=UF +v*(n+Math.min(C(x),d*x))+d*C(v);
       let Zq=(j?R===0?(j-1)*n+d*C(j-1):lgs[3*(Math.min(R,Math.floor(d/2))+1)]+(j-1)*n+d*C(j-1):0)+z*(n+d*Math.max(0,j-1));
       if(j && Math.min(by,Cx,Zq)>=S-2*L-mark-25){const ell0=Math.max(0,d-2*R-1);Zq=Math.min(Zq,clog(BigInt(R?3*(R+1):1)*W(d,j-1,ell0,n,z)));}
       if(Math.min(by,Cx,Zq)>B){B=Math.min(by,Cx,Zq);worstCell=[x,z,R,by,Cx,Zq,gd-mark-L];}count++;cellSum+=pow(Math.min(by,Cx,Zq))*cellMark;
     }
     by=count?clog(cellSum)-mark:-Infinity;
     if(m===0 && by+mark>unf)worstD=[d,worstCell,count];
   }
   if(by>-Infinity){unf=Math.max(unf,by+mark);N++;unfSum+=pow(by+mark);}

  }
  if(N)unf=clog(unfSum);else unf=-Infinity;
  const tiny=a===12&&m?({4:82,8:48,12:33})[m]:Infinity;
 if(tiny===undefined)throw Error('missing literal small-mass cap');
 const E=m?Math.min(raw,abs,unf,tiny):unf;if(E>-Infinity)sumAll+=pow(E);
  if(E>M){M=E;pt=[m,raw,abs,unf,worstD];}
 }
 const margin=clog(supply)-clog(sumAll*share);
 if(supply<=0n)throw Error('empty clean supply');
 if(margin<min){min=margin;limiting=[a,Number((sumAll*share*1000000n)/supply)];}
 if(sumAll*share<supply)good.push(a);else {bad.push(a);if(a%2===0||a>=105)details.push([a,margin,pt]);}
}
console.log(JSON.stringify({bad,minimum:min,limiting,exponents:good.length,first:good[0],mapRows,fRows,baseRows,weightedStates:wc.size}));
if(bad.length)throw Error('finite residual');
console.log('q5 exact missing bridge a12..52 PASS');