const exc=[60,180,488,828,900,1476,1548,1620,2432,2674,4376,4618,4860,6594,6618,13128,13152,13176];
const sign=i=>[0,(i/3)|0,i%3];
const digits=w=>Array.from({length:9},(_,i)=>Math.floor(w/3**i)%3);
function ok(rows){
 let h=(rows.reduce((z,[,r])=>z+r,0)-1)/3;
 if(!Number.isInteger(h))throw Error("dimension");
 const R=Array(9).fill(0), W=rows.map(([i,r])=>[0,1,2].map(p=>sign(i).flatMap((d,j)=>Array.from({length:r},(_,k)=>3*j+(p+k+3-d)%3))));
 function go(i){
  if(i===W.length)return R.every(x=>h<=x&&x<=h+1);
  for(const v of W[i]){for(const j of v)R[j]++;
   const found=R.every(x=>x<=h+1)&&go(i+1);
   for(const j of v)R[j]--;
   if(found)return true;
  }return false;
 }
 return go(0);
}
const T=[];
for(const w of exc){
 const r=digits(w),base=r.flatMap((x,i)=>x?[[i,x]]:[]);
 if(ok(base))throw Error("not exception");
 let a=[],b=[];
 for(let i=0;i<9;i++){
  let x=r[i],sub=base.filter(([j])=>j!==i);
  for(let u=0;u<=3;u++)for(let v=0;v<=3-u;v++)if(u+v>=2&&(u+2*v)%3===x){
   if(ok([...sub,...Array.from({length:u},()=>[i,1]),...Array.from({length:v},()=>[i,2])]))(u+v===2?a:b).push([i,u,v]);
  }
 }
 T.push({w,a,b});
}
for(const {w,a,b} of T){
 const r=digits(w),j=r.findIndex(Boolean),d=(Math.floor(j/3)+j%3)%3;
 if(r.some((x,i)=>x&&(Math.floor(i/3)+i%3)%3!==d))throw Error("antidiagonal");
 const off=r.flatMap((_,i)=>(Math.floor(i/3)+i%3)%3!==d?[i]:[]);
 if(off.length!==6||JSON.stringify(a)!==JSON.stringify(off.map(i=>[i,1,1]))||
 JSON.stringify(b)!==JSON.stringify(off.flatMap(i=>[[i,0,3],[i,3,0]])))throw Error("split criterion");
}
let checks=0;
for(let m=2;m<=8;m++)for(let s=1;s<=2&&s<m;s++)for(let p=0;p<3;p++){
 const h=[0,0,0];for(let i=0;i<m;i++)h[(p+i)%3]++;
 const lo=[m,m,m],hi=[0,0,0],left=h.slice(),v=[0,0,0];
 function word(i){
  if(i===m){for(let j=0;j<3;j++){lo[j]=Math.min(lo[j],v[j]);hi[j]=Math.max(hi[j],v[j]);}return;}
  for(let c=0;c<3;c++)if(left[c]){let j=(c+3-Number(i<s))%3;left[c]--;v[j]++;word(i+1);v[j]--;left[c]++;}
 }
 word(0);
 for(let c=0;c<3;c++){let d=(c+1)%3;
 if(lo[c]!==Math.max(0,h[c]-s,h[d]-(m-s))||hi[c]!==Math.min(m-s,h[c])+Math.min(s,h[d]))throw Error("endpoints");
 if((s===1&&m>=3||s===2&&m>=6)&&(lo[c]!==h[c]-s||hi[c]!==h[c]+s))throw Error("saturation");
 checks++;
 }
}
console.log(JSON.stringify({splitRows:T.length,literalEndpointChecks:checks}));
