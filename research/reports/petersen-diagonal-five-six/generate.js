
function diagonal(m){
 const p=2*m+2,U=2*m+2,T=2*m,maskmax=1<<m,edge=[];
 for(let r=0;r<m;r++)edge.push([r,r+m]);
 for(let r=0;r<m;r++)edge.push([r+m,(r+1)%m+m]);
 const key=a=>String.fromCharCode(...a.map(x=>x+1)), dec=s=>Array.from(s,x=>x.charCodeAt(0)-1);
 const mask=a=>a.slice(0,m).reduce((x,y,i)=>x|((y>=0?1:0)<<i),0);
 const localMemo=new Map,transMemo=new Map;
 function locals(inM,a,b){
  const id=[inM,a,b].join(":");if(localMemo.has(id))return localMemo.get(id);
  const L=[];
  for(let x=0;x<(1<<(2*m));x++){
   const d=Array(2*m).fill(0),es=[];
   for(let j=0;j<m;j++)if(inM>>j&1){d[j]++;es.push([j,U+j]);}
   if(a>=0){d[a]++;es.push([T,U+a]);}
   if(b>=0){d[b]++;es.push([T+1,U+b]);}
   for(let j=0;j<edge.length;j++)if(x>>j&1){const [u,v]=edge[j];d[u]++;d[v]++;es.push([U+u,U+v]);}
   if(d.slice(m).some(z=>z!==2)||d.slice(0,m).some(z=>z<1||z>2))continue;
   let out=0;
   for(let j=0;j<m;j++)if(d[j]===1){out|=1<<j;es.push([U+j,U+2*m+j]);}
   L.push({out,x,es});
  }
  localMemo.set(id,L);return L;
 }
 function step(s,a=-1,b=-1){
  const id=s+":"+a+":"+b;if(transMemo.has(id))return transMemo.get(id);
  const q=dec(s),rows=[];
  for(const {out,x,es} of locals(mask(q),a,b)){
   const aug=Array.from({length:U+3*m},()=>[]);
   const add=(u,v)=>{aug[u].push(v);aug[v].push(u);};
   for(let i=0;i<p;i++)if(q[i]>i)add(i,q[i]);
   for(const [u,v] of es)add(u,v);
   const t=Array(p).fill(-1),seen=new Set;
   const cv=i=>i<m||i>=p?(i>=U+2*m?i-U-2*m:-1):i;
   const active=[];
   for(let i=0;i<p;i++)if(i<m?(out>>i&1):q[i]>=0||(i===T&&a>=0)||(i===T+1&&b>=0))active.push(i);
   for(const j of active){
    if(t[j]>=0)continue;
    let u=j<m?U+2*m+j:j,v=-1;
    if(aug[u].length!==1)throw Error("bad open degree");
    while(!seen.has(u)){
     seen.add(u);const w=aug[u].find(x=>x!==v);
     if(w===undefined)break;v=u;u=w;
    }
    const k=cv(u);
    if(k<0||k===j||t[k]>=0)throw Error("bad new port");
    t[j]=k;t[k]=j;
   }
   if(aug.some((xs,i)=>xs.length&&!seen.has(i)))continue;
   rows.push([key(t),out,x]);
  }
  transMemo.set(id,rows);return rows;
 }
 function start(mask,twist=true){
  const r=Array(p).fill(-1);
  for(let i=0;i<m;i++)if(mask>>i&1){const j=(i+ +twist)%m;r[j]=m+i;r[m+i]=j;}
  return key(r);
 }
 function closed(s,out){
  const q=dec(s);if(mask(q)!==out)return false;
  let seen=0,u=T;
  for(;;){
   const v=q[u];if(v===T+1)return seen===out;
   if(v<0||v>=T)return false;
   const bit=v%m;
   if(seen>>bit&1)return false;
   seen|=1<<bit;u=v<m?v+m:v-m;
  }
 }
 function scan(S,a=-1,b=-1){
  return [...new Set(S.flatMap(s=>step(s,a,b).map(x=>x[0])))].sort();
 }
 function orbit(X){
  const A=[],D=new Map;
  for(;;){
   const z=X.join("");
   if(D.has(z))return {A,pre:D.get(z),per:A.length-D.get(z)};
   D.set(z,A.length);A.push(X);X=scan(X);
   if(A.length>75)throw Error("long orbit");
  }
 }
 const clip=(t,O)=>t<O.pre?t:O.pre+(t-O.pre)%O.per;
 function screen(){
  const all=[];let pre=0,phase=new Set;
  const log=O=>{pre=Math.max(pre,O.pre);phase.add(O.per);return O;};
  for(let a of [0,m])for(let b=0;b<2*m;b++){
   const S=[],P=[];
   for(let j=0;j<maskmax;j++){
    const startv=start(j);
    S.push(log(orbit(scan([startv],a,b))));
    const pre=log(orbit(scan([startv],a,-1)));
    P.push({pre,after:pre.A.map(k=>log(orbit(scan(k,-1,b))))});
   }
   all.push({a,b,S,P});
  }
  const bad=[];let looked=0;
  for(const R of all)for(let k=1;k<=22;k++)for(let d=0;d<k;d++){
   const {a,b}=R;if(a===b&&!d)continue;
   const yes=d===0?R.S.some((o,s)=>o.A[clip(k-1,o)].some(x=>closed(x,s))):
    R.P.some(({pre,after},s)=>{const O=after[clip(d-1,pre)];return O.A[clip(k-d-1,O)].some(x=>closed(x,s));});
   const target=k%2===0||((d+(b%m)*k+ +(b>=m)+ +(a>=m))%2===1);
   looked++;if(yes!==target)bad.push({k,d,a,b,yes,target});
  }
  return {m,pre,period:[...phase],looked,bad};
 }
 return {screen,step,start,closed,dec,mask,edge,maskmax};
}

function pumpMany(m,B,P){
 const D=diagonal(m), L=1<<(2*m);
 const gadget=Array.from({length:D.maskmax},(_,i)=>{
  const st=D.start(i,false);
  let X=new Map([[st,[]]]);
  for(let j=0;j<P;j++){
   const Y=new Map;
   for(const [a,w] of X)for(const [b,out,q] of D.step(a))if(!Y.has(b))Y.set(b,[...w,out*L+q]);
   X=Y;
  }
  return X.get(st)??null;
 });
 function witness(k,d,a,b,need){
  for(let j=0;j<D.maskmax;j++){
   const st=D.start(j);let X=new Map([["0"+st,{s:st,flags:0,w:[],p:[0,0]}]]);
   for(let i=0;i<=k;i++){
    const gap=i===0?-1:d===0?0:i<=d?0:1;
    const Y=new Map;
    for(let a of X.values()){
     if(gap>=0&&(need>>gap&1)&&!(a.flags>>gap&1)&&gadget[D.mask(D.dec(a.s))]){
      const ps=a.p.slice();ps[gap]=i;a={...a,flags:a.flags|(1<<gap),p:ps};
     }
     Y.set(a.flags+a.s,a);
    }
    if(i===k){
     for(const a of Y.values())if((a.flags&need)===need&&D.closed(a.s,j))return {k,d,w:a.w,p:a.p};
    }else{
     X=new Map;
     for(const q of Y.values())for(const [s,out,x] of D.step(q.s,i===0?a:-1,i===d?b:-1)){
      const id=q.flags+s;if(!X.has(id))X.set(id,{...q,s,w:[...q.w,out*L+x]});
     }
    }
   }
  }
  return null;
 }
 const limit=B+P,missing=[],rows=[];
 function test(k,d,a,b,need){
   if(k<3||(!d&&a===b))return;
   if(m%2===0&&k%2!==0&&(d+(b%m)*k+ +(b>=m)+ +(a>=m))%2===0)return;
   const w=witness(k,d,a,b,need);
   if(!w)missing.push({k,d,a,b,need});
   else rows.push({...w,a,b});
 }
 for(let a of [0,m])for(let b=0;b<2*m;b++){
   for(let q=0;q<limit;q++)test(q+1,0,a,b,+(q>=B));
   for(let p=0;p<limit;p++)for(let q=0;q<limit;q++)test(p+q+2,p+1,a,b,+(p>=B)+2* +(q>=B));
 }
 return {B,P,gadget,rows,missing};
}

const m=Number(process.argv[2]);
if(m!==5&&m!==6)throw Error("use multiplier 5 or 6");
const a=pumpMany(m,2,2);
if(a.missing.length)throw Error(JSON.stringify(a.missing));
console.log(JSON.stringify({gadgets:a.gadget.map(x=>x??[]),records:a.rows.map(t=>[t.k,t.d,t.a,t.b,t.w,...t.p])}));
