function tournament(kind){
 const n=25,A=Array.from({length:n},()=>new Uint8Array(n));
 const host=(i,j)=>{
  const d=(j-i+25)%25;
  const C5=(a,b)=>[1,2].includes((b-a+5)%5);
  if(kind===0||kind===3)return d<=12;
  if(kind===1){const a=Math.floor(i/5),b=Math.floor(j/5);return a===b?C5(i%5,j%5):C5(a,b);}
  if(kind===2){if(i===0||j===24)return true;if(j===0||i===24)return false;const dif=(j-i+23)%23;for(let b=1;b<23;b++)if(b*b%23===dif)return true;return false;}
  if(kind>=4){const split=[5,7,9,11,13,15,17,19,21][kind-4],g=i>=split,h=j>=split; if(g!==h)return !g;const m=g?25-split:split, x=(j-i+m)%m;return 2*x<m;}
 };
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const e=+host(i,j);A[i][j]=e;A[j][i]=1-e;}
 if(kind===3){
  let s=0xc75a26;
  const r=()=>{s=(s^(s<<13));s^=s>>>17;s^=s<<5;return(s>>>0)%n;};
  for(let i=0;i<103;i++){
   const a=r(),b=r(),c=r();
   if(a===b||b===c||a===c)continue;
   if((A[a][b]===A[b][c])&&(A[b][c]===A[c][a]))for(const [u,v] of [[a,b],[b,c],[c,a]]){A[u][v]^=1;A[v][u]^=1;}
  }
 }
 return A;
}
function findEmbedding(T,G,tx=false,limit=1000000){
 const n=G.length,m=T.length,full=(1<<n)-1;
 const row=G.map(r=>Array.from(r).reduce((x,b,j)=>x+(b<<j),0));
 const pc=x=>{x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;};
 const deg=row.map(pc), N=T.map(r=>r.filter(([,s])=>s===1).length);
 const C=T.map((r,v)=>deg.reduce((a,b,i)=>a|((b>=N[v]&&n-1-b>=r.length-N[v])?1<<i:0),0));
 const out=new Int8Array(m).fill(-1);let visits=0,halt=false;
 if(tx){let hi=0;for(let z=1;z<m;z++)if(T[z].length>T[hi].length)hi=z;C[hi]&=1;}
 function test(free){
  if(++visits>limit){halt=true;return false;}
  let v=-1, k=n+1;
  for(let i=0;i<m;i++)if(out[i]===-1){
   const c=pc(C[i]&free);if(!c)return false;
   if(c<k||(c===k&&T[i].length>T[v].length)){v=i;k=c;}
  }
  if(v===-1)return true;
  let D=C[v]&free;
  while(D){
   const b=D&-D;D^=b;
   const p=31-Math.clz32(b),old=[];
   out[v]=p;
   let okay=true;
   for(const [w,e] of T[v])if(out[w]<0){
    old.push([w,C[w]]);
    const mask=e===1?row[p]:full^(row[p]|b);
    C[w]&=mask;
    if(!(C[w]&(free^b)))okay=false;
   }
   if(okay&&test(free^b))return true;
   for(const [w,n] of old)C[w]=n;
   out[v]=-1;
   if(halt)return false;
  }
  return false;
 }
 if(!test(full))return {state:halt?"limit":"exhausted",visits};
 if(new Set(out).size!==m)throw Error("noninjective");
 for(let v=0;v<m;v++)for(const [w,e] of T[v])if(e===1&&!G[out[v]][out[w]])throw Error("arc");
 return {state:"found",visits,map:Array.from(out)};
}

const P=JSON.parse(require("node:zlib").gunzipSync(Buffer.from(require("node:fs").readFileSync("LOW25-REPLAY.json.gz.b64","utf8"),"base64"))).first;
const result={found:0,exhausted:[],limit:[],maxVisits:0};
for(let g=0;g<13;g++){
 const G=tournament(g);
 for(const x of P){
  const q=findEmbedding(x.A,G,g===0||g===1);
  result.maxVisits=Math.max(result.maxVisits,q.visits);
  if(q.state==="found")result.found++;
  else result[q.state].push({host:g,key:x.key,visits:q.visits});
 }
}
console.log(JSON.stringify({trees:P.length,hosts:13,...result}));
