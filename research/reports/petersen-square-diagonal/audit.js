
function auditSquare(Z){
 const columns=2,M=4,live=(x,b)=>Math.floor(x/2**b)%2===1,mask=c=>Math.floor(c/256);
 const newGraph=n=>Array.from({length:n},()=>[]);
 function link(G,a,b){if(a===b||G[a].includes(b))throw Error("wrong edge");G[a].push(b);G[b].push(a);}
 function walk(G,a,b) {
  const X=[],S=new Set;let p=-1;
  for(;;){if(a===undefined||S.has(a))throw Error("loop or dead end");X.push(a);S.add(a);if(a===b)return X;
   const z=G[a].find(u=>u!==p);p=a;a=z;}
 }
 const pathrows=[],gps=[];
 function inside(c,fn){
  for(let r=0;r<4;r++){
   if(live(c,r))fn(r,r+4);
   if(live(c,r+4))fn(r+4,(r+1)%4+4);
  }
 }
 function localGadget(x,W){
  if(W.length!==2||mask(W[1])!==x)throw Error("gadget shape");
  const G=newGraph(24);
  for(let j=0;j<4;j++)if(live(x,j))link(G,16+j,j);
  for(const [i,c] of W.entries()){
   inside(c,(u,v)=>link(G,8*i+u,8*i+v));
   for(let j=0;j<4;j++)if(live(c,j+8))link(G,8*i+j,(i===0?8:20)+j);
  }
  if(!G.every((a,i)=>a.length===(i<16?2:+live(x,(i-16)%4))))throw Error("degrees");
  const P=[];
  for(let r=0;r<4;r++)if(live(x,r))P.push([r,walk(G,16+r,20+r).slice(1,-1)]);
  const interior=P.flatMap(z=>z[1]);
  if(interior.length!==16||new Set(interior).size!==16||interior.some(i=>i>=16))throw Error("gadget overlap or omissions");
  return P;
 }
 for(let x=1;x<15;x++)gps[x]=localGadget(x,Z.gadgets[x]);
 function path(k,d,a,b,W){
  const N=4*k,G=newGraph(2*N);
  if(W.length!==k)throw Error("length");
  for(const [i,c] of W.entries()){
   if(c<0||c>=4096)throw Error("letter range");
   const v=r=>r*k+i;
   inside(c,(u,w)=>{
    const x=v(u),y=v(w);
    if(y!==x+N&&!(x>=N&&y>=N&&((y-x+N)%N===k||(x-y+N)%N===k)))throw Error("invalid spoke or jump");
    link(G,x,y);
   });
   for(let j=0;j<4;j++)if(live(c,j+8))link(G,v(j),(v(j)+1)%N);
  }
  const s=a*k,t=b*k+d;
  if(!G.every((xs,i)=>xs.length===(i===s||i===t?1:2)))throw Error("spanning degree");
  const P=walk(G,s,t);
  if(P.length!==2*N)throw Error("path misses vertices");
  return P;
 }
 function domain(k,d,a,b){
  return !(d===0&&a===b)&&
    (k%2===0||(d+(b%4)*k+ +(a>=4)+ +(b>=4))%2===1)&&
    !(k===2&&d===0&&a===4&&b===6)&&
    (d===0?k<=4:d<=4&&k-d<=4);
 }
 const seen=new Set;let checked=0;
 for(const [k,d,a,b,W,h,i] of Z.records){
  if(!domain(k,d,a,b)||!([0,4].includes(a))||b<0||b>=8||d<0||d>=k)throw Error("unexpected key");
  const ha=d===0?k>=3:d>=3,hb=!!d&&k-d>=3;
  if(ha?(!(1<=h&&h<=(d||k))||!gps[mask(W[h-1])]):h!==0)throw Error("first insertion");
  if(hb?(!(d<i&&i<=k)||!gps[mask(W[i-1])]):i!==0)throw Error("second insertion");
  const id=[k,d,a,b].join(":");if(seen.has(id))throw Error("duplicate");seen.add(id);
  const P=path(k,d,a,b,W);pathrows.push({k,d,a,b,h,i,P});
  for(let x=0;x<=(ha?3:0);x++)for(let y=0;y<=(hb?3:0);y++){
   const word=[];
   for(let j=0;j<=W.length;j++){
    if(j===h&&x)for(let p=0;p<x;p++)word.push(...Z.gadgets[mask(W[h-1])]);
    if(j===i&&y)for(let p=0;p<y;p++)word.push(...Z.gadgets[mask(W[i-1])]);
    if(j<W.length)word.push(W[j]);
   }
   path(k+2*(x+y),d?d+2*x:0,a,b,word);checked++;
  }
 }
 let cases=0;
 for(let k=1;k<=8;k++)for(let d=0;d<k;d++)for(let a of [0,4])for(let b=0;b<8;b++)if(domain(k,d,a,b)){
  if(!seen.has([k,d,a,b].join(":")))throw Error("missing key");cases++;
 }
 if(cases!==seen.size)throw Error("count mismatch");
 return {cases,checked,gadgets:gps.filter(Boolean).length,pathrows,gps};
}

const r=auditSquare(JSON.parse(require("node:fs").readFileSync(process.argv[2],"utf8")));
console.log(JSON.stringify({cases:r.cases,gadgets:r.gadgets,checked:r.checked}));
