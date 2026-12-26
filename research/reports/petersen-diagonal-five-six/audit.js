
function auditMany(Z,m,B,P){
 const block=2**(2*m), newN=2*m*P, live=(x,b)=>Math.floor(x/2**b)%2===1, mask=c=>Math.floor(c/block);
 const newGraph=n=>Array.from({length:n},()=>[]);
 function link(G,a,b){if(a===b||G[a].includes(b))throw Error("wrong edge");G[a].push(b);G[b].push(a);}
 function walk(G,a,b) {
  const X=[],S=new Set;let p=-1;
  for(;;){if(a===undefined||S.has(a))throw Error("loop or dead end");X.push(a);S.add(a);if(a===b)return X;
   const z=G[a].find(u=>u!==p);p=a;a=z;}
 }
 const pathrows=[],gps=[];
 function inside(c,fn){
  for(let r=0;r<m;r++){
   if(live(c,r))fn(r,r+m);
   if(live(c,r+m))fn(r+m,(r+1)%m+m);
  }
 }
 function localGadget(x,W){
  if(W.length!==P||mask(W[P-1])!==x)throw Error("gadget shape");
  const G=newGraph(newN+2*m);
  for(let j=0;j<m;j++)if(live(x,j))link(G,newN+j,j);
  for(const [i,c] of W.entries()){
   inside(c,(u,v)=>link(G,2*m*i+u,2*m*i+v));
   for(let j=0;j<m;j++)if(live(c,j+2*m))link(G,2*m*i+j,(i+1<P?2*m*(i+1):newN+m)+j);
  }
  if(!G.every((a,i)=>a.length===(i<newN?2:+live(x,(i-newN)%m))))throw Error("degrees");
  const R=[];
  for(let r=0;r<m;r++)if(live(x,r))R.push([r,walk(G,newN+r,newN+m+r).slice(1,-1)]);
  const interior=R.flatMap(z=>z[1]);
  if(interior.length!==newN||new Set(interior).size!==newN||interior.some(i=>i>=newN))throw Error("gadget overlap or omissions");
  return R;
 }
 for(let x=1;x<2**m-1;x++)if(Z.gadgets[x]?.length)gps[x]=localGadget(x,Z.gadgets[x]);
 function path(k,d,a,b,W){
  const N=m*k,G=newGraph(2*N);
  if(W.length!==k)throw Error("length");
  for(const [i,c] of W.entries()){
   if(c<0||c>=block*2**m)throw Error("letter range");
   const v=r=>r*k+i;
   inside(c,(u,w)=>{
    const x=v(u),y=v(w);
    if(y!==x+N&&!(x>=N&&y>=N&&((y-x+N)%N===k||(x-y+N)%N===k)))throw Error("invalid spoke or jump");
    link(G,x,y);
   });
   for(let j=0;j<m;j++)if(live(c,j+2*m))link(G,v(j),(v(j)+1)%N);
  }
  const s=a*k,t=b*k+d;
  if(!G.every((xs,i)=>xs.length===(i===s||i===t?1:2)))throw Error("spanning degree");
  const P=walk(G,s,t);
  if(P.length!==2*N)throw Error("path misses vertices");
  return P;
 }
 function domain(k,d,a,b){
  return k>=3&&!(d===0&&a===b)&&
    (m%2!==0||k%2===0||(d+(b%m)*k+ +(a>=m)+ +(b>=m))%2===1)&&
    (d===0?k<=B+P:d<=B+P&&k-d<=B+P);
 }
 const seen=new Set;let checked=0;
 for(const [k,d,a,b,W,h,i] of Z.records){
  if(!domain(k,d,a,b)||!([0,m].includes(a))||b<0||b>=2*m||d<0||d>=k)throw Error("unexpected key");
  const ha=d===0?k>=B+1:d>=B+1,hb=!!d&&k-d>=B+1;
  if(ha?(!(1<=h&&h<=(d||k))||!gps[mask(W[h-1])]):h!==0)throw Error("first insertion");
  if(hb?(!(d<i&&i<=k)||!gps[mask(W[i-1])]):i!==0)throw Error("second insertion");
  const id=[k,d,a,b].join(":");if(seen.has(id))throw Error("duplicate");seen.add(id);
  const route=path(k,d,a,b,W);pathrows.push({k,d,a,b,h,i,P:route});
  for(let x=0;x<=(ha?3:0);x++)for(let y=0;y<=(hb?3:0);y++){
   const word=[];
   for(let j=0;j<=W.length;j++){
    if(j===h&&x)for(let p=0;p<x;p++)word.push(...Z.gadgets[mask(W[h-1])]);
    if(j===i&&y)for(let p=0;p<y;p++)word.push(...Z.gadgets[mask(W[i-1])]);
    if(j<W.length)word.push(W[j]);
   }
   path(k+P*(x+y),d?d+P*x:0,a,b,word);checked++;
  }
 }
 let cases=0;
 for(let k=1;k<=2*(B+P);k++)for(let d=0;d<k;d++)for(let a of [0,m])for(let b=0;b<2*m;b++)if(domain(k,d,a,b)){
  if(!seen.has([k,d,a,b].join(":")))throw Error("missing key");cases++;
 }
 if(cases!==seen.size)throw Error("count mismatch");
 return {cases,checked,gadgets:gps.filter(Boolean).length,pathrows,gps};
}

const fs=require("node:fs");
const r=auditMany(JSON.parse(fs.readFileSync(process.argv[2],"utf8")),Number(process.argv[3]),2,2);
console.log(JSON.stringify({cases:r.cases,gadgets:r.gadgets,checked:r.checked}));
