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
const caps={"7":{"2":45,"4":44,"6":37},"8":{"2":62,"4":57,"6":53,"8":36},"9":{"2":84,"4":73,"6":70,"8":57},"10":{"2":113,"4":91,"6":91,"8":80,"10":57},"11":{"2":148,"4":115,"6":115,"8":105,"10":85},"12":{"2":190,"4":145,"6":139,"8":134,"10":116,"12":85},"13":{"2":240,"4":182,"6":164,"8":167,"10":151,"12":123},"14":{"2":299,"4":227,"6":195,"8":201,"10":191,"12":163,"14":123},"15":{"2":366,"4":279,"6":234,"8":235,"10":234,"12":210,"14":171},"16":{"2":445,"4":340,"6":282,"8":269,"10":278,"12":259,"14":223,"16":171},"17":{"2":533,"4":411,"6":338,"8":310,"10":322,"12":316,"14":281,"16":232},"18":{"2":634,"4":491,"6":404,"8":362,"10":367,"12":374,"14":346,"16":297,"18":233},"19":{"2":745,"4":583,"6":479,"8":423,"10":413,"12":431,"14":415,"16":370,"18":306},"20":{"2":872,"4":685,"6":563,"8":493,"10":467,"12":488,"14":484,"16":446,"18":387,"20":307},"21":{"2":1010,"4":801,"6":660,"8":573,"10":533,"12":545,"14":557,"16":533,"18":473,"20":398},"22":{"2":1165,"4":929,"6":766,"8":663,"10":607,"12":604,"14":630,"16":619,"18":569,"20":492,"22":398},"23":{"2":1333,"4":1071,"6":887,"8":764,"10":693,"12":672,"14":703,"16":706,"18":669,"20":597,"22":504},"24":{"2":1519,"4":1228,"6":1019,"8":877,"10":790,"12":752,"14":776,"16":793,"18":771,"20":707,"22":618,"24":504},"25":{"2":1720,"4":1399,"6":1166,"8":1002,"10":898,"12":846,"14":850,"16":881,"18":877,"20":828,"22":738,"24":631},"26":{"2":1940,"4":1588,"6":1327,"8":1141,"10":1019,"12":951,"14":931,"16":972,"18":984,"20":950,"22":871,"24":761,"26":631},"27":{"2":2177,"4":1791,"6":1503,"8":1293,"10":1151,"12":1067,"14":1031,"16":1063,"18":1090,"20":1072,"22":1009,"24":905,"26":775},"28":{"2":2434,"4":2015,"6":1696,"8":1459,"10":1298,"12":1195,"14":1144,"16":1154,"18":1197,"20":1196,"22":1150,"24":1053,"26":929,"28":775},"29":{"2":2710,"4":2253,"6":1905,"8":1642,"10":1458,"12":1337,"14":1268,"16":1254,"18":1303,"20":1324,"22":1296,"24":1216,"26":1090,"28":944},"30":{"2":3007,"4":2515,"6":2133,"8":1839,"10":1631,"12":1490,"14":1403,"16":1373,"18":1412,"20":1452,"22":1441,"24":1379,"26":1266,"28":1116,"30":945},"31":{"2":3325,"4":2792,"6":2376,"8":2055,"10":1822,"12":1658,"14":1554,"16":1505,"18":1523,"20":1580,"22":1587,"24":1543,"26":1446,"28":1304,"30":1132},"32":{"2":3665,"4":3094,"6":2642,"8":2286,"10":2026,"12":1841,"14":1718,"16":1653,"18":1644,"20":1709,"22":1733,"24":1711,"26":1633,"28":1498,"30":1332,"32":1133},"33":{"2":4028,"4":3412,"6":2923,"8":2538,"10":2250,"12":2038,"14":1896,"16":1814,"18":1783,"20":1837,"22":1884,"24":1882,"26":1824,"28":1708,"30":1539,"32":1350},"34":{"2":4414,"4":3758,"6":3230,"8":2806,"10":2489,"12":2253,"14":2091,"16":1990,"18":1942,"20":1966,"22":2036,"24":2054,"26":2015,"28":1918,"30":1764,"32":1569,"34":1350},"35":{"2":4825,"4":4121,"6":3553,"8":3097,"10":2748,"12":2483,"14":2298,"16":2179,"18":2113,"20":2108,"22":2188,"24":2225,"26":2205,"28":2129,"30":1994,"32":1807,"34":1587},"36":{"2":5260,"4":4513,"6":3903,"8":3406,"10":3024,"12":2732,"14":2524,"16":2383,"18":2300,"20":2274,"22":2340,"24":2397,"26":2401,"28":2348,"30":2231,"32":2052,"34":1839,"36":1588}};
const small=[1,1,2,5,14,51,267,2328,56092,10494213,49487367289].map(x=>clog(BigInt(x)));
let bad=[],good=[],details=[],min=Infinity;
for(let a=7;a<=35;a++){
 const target=a+5,l=(target+[3,2,1][target%3])/3,d=target-l;
 const S=l*d*(d+1)/2-d*d-l*l-1,L=lgs[a+4],share=BigInt(a+4),supply=goodExact(d,l,0)/(gl(d)*gl(l));
 if(!(2*target-1-d*l<=-2 && l-d*(d+1)/2<=-2))throw Error('clean support');
 let M=-1,pt,sumAll=0n;
 for(let m=0;m<=a;m+=2){
  const c=a-m;
  const mov=up(8*c*m*m+m**3+8*m*m,32);
  const di=up(4*c*c+3*m*m+3*c*m,2);
  const log=a+2*m+2*lgs[a+1]+7*c+19;
  const raw=up(c*c*(c+1),8)+mov+di+log;
  const abs=Math.min(G[c],small[c]??Infinity)+c*c+mov+di+log;
  const ell=m+5,r=m/2,b=c,beta=m*m/4-m/2,j=Math.min(b,beta);
  let unf=-1,N=0,unSum=0n;
  for(let d=0;d<=b;d++){
   if((d===0)!==(b===0))continue;
   const n=d*(d+1)/2,f=b-d;
   const mark=m===2?b+5*d+7:m?r*r*b+j*b+(beta+5)*d+up(m**3+8*m*m,32)+2*j+3*m+5*lgs[a+1]+20:5*d+3;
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
if(bad.length)throw Error('normal small residual '+JSON.stringify([bad,details]));
console.log('normal 27 exact finite 7..35 PASS');
