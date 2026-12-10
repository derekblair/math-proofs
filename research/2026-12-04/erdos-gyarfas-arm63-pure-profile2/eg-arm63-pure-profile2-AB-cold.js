
function solve(kind,t,ms=2200,nodes=100000){
 const A=kind==="A", na=(A?4:5)-t,nb=5-t,
 mask=[...(A?[]:[0]),...Array(na).fill(1),...Array(nb).fill(2),...Array(t).fill(3)];
 while(mask.length<11)mask.push(0);
 if(mask.length!==11)throw mask;
 const cap=[A?1:2,2,2,2,2,2,...Array(11).fill(3)];if(!A)cap[6]=2;
 const g=Array.from({length:54},()=>[]),H=[],E=[],dg=Array(17).fill(0),use=Array(17).fill(0);
 let O={kind,t,mask,P:0,On:0,H:0,root:0,base:0,pair:0,c:false,w:null,partial:null,queries:0};
 const start=Date.now();let steps=0;const stop=()=>++steps>=nodes||((steps&127)===0&&Date.now()-start>ms);
 function put(u,v){g[u].push(v);g[v].push(u);E.push([u,v]);}
 function pop(u,v){if(g[u].pop()!==v||g[v].pop()!==u)throw "undo";E.pop();}

 function safe(u,v,L=6){
  O.queries++;const d=new Uint8Array(54);d[u]=1;
  function dfs(x,k){if(x===v)return true;if(k===L)return false;
   for(const y of g[x])if(!d[y]){d[y]=1;const z=dfs(y,k+1);d[y]=0;if(z)return true;}return false;}
  return !dfs(u,0);
 }
 function add(u,v){const l=20+H.length;H.push([u,v]);dg[u]++;dg[v]++;put(u,l);put(v,l);}
 function un(u,v){const l=19+H.length;pop(v,l);pop(u,l);H.pop();dg[u]--;dg[v]--;}
 const pairAdd=(u,v,l)=>{put(u,l);put(v,l);};
 const pairPop=(u,v,l)=>{pop(v,l);pop(u,l);};
 for(let j=0;j<3;j++){put(j,17);put(3+j,18);}
 put(A?0:6,19);add(0,3);
 if(!A)pairAdd(19,20,42);
 let Far=null;
 function pairAll(Q,l){
  O.root++;
  if(!O.partial)O.partial={E:E.slice(),Q:Q.slice()};

  const U=H.map((_,i)=>20+i).filter(x=>!Q.includes(x)),bits=U.reduce((a,b)=>a|1<<(b-20),0);
  if(U.some(i=>!(Far[i-20]&bits)))return false;
  const T=U.map(u=>U.filter(v=>(Far[u-20]>>(v-20)&1)&&safe(u,v)));

  if(T.some(A=>!A.length))return false;
  O.base++;
  function go(R,m){
   O.pair++;if(stop()){O.c=true;return true;}
   if(!R.length){O.w={E:E.slice(),Q:Q.slice()};return true;}
   let a=-1,C=null;for(let u of R){let L=T[U.indexOf(u)].filter(v=>R.includes(v)&&safe(u,v));if(!L.length)return false;if(a<0||L.length<C.length){a=u;C=L;}}
   for(let b of C){pairAdd(a,b,m);if(go(R.filter(u=>u!==a&&u!==b),m+1))return true;pairPop(a,b,m);}
   return false;
  }
  return go(U,l);
 }
 function leaf(){
  O.H++;if(H.length!==22)throw H;
  Far=H.map((_,i)=>{const d=new Int8Array(54);d.fill(-1);d[20+i]=0;const Q=[20+i];for(const x of Q)if(d[x]<6)for(const y of g[x])if(d[y]<0){d[y]=d[x]+1;Q.push(y);}let m=0;for(let j=0;j<22;j++)if(d[20+j]<0)m|=1<<j;return m;});
  const outside=H.map(([u,v],i)=>u>=6&&v>=6?20+i:-1).filter(i=>i>=0);
  if(!A){
   for(let u of outside)if(safe(19,u)){
    if(stop()){O.c=true;return true;}
    pairAdd(19,u,43);if(pairAll([20,u],44))return true;pairPop(19,u,43);
   }
  }else{
   const q=H.find(([u,v])=>u===3&&v>=6)?.[1];
   const T=outside.filter(i=>H[i-20].every(u=>!(mask[u-6]&1)&&u!==q)&&safe(19,i));
   const Z=outside.filter(i=>H[i-20].every(u=>!mask[u-6])&&safe(20,i));if(!Z.length)return false;
   for(let j=0;j<T.length;j++)for(let k=j+1;k<T.length;k++){
    const u=T[j],v=T[k];
    if(!safe(u,v,4))continue;
    if(stop()){O.c=true;return true;}
    pairAdd(19,u,42);pairAdd(19,v,43);
    for(let z of Z)if(z!==u&&z!==v&&H[z-20].every(x=>!H[u-20].includes(x)&&!H[v-20].includes(x))&&safe(20,z)){
     pairAdd(20,z,44);if(pairAll([20,u,v,z],45))return true;pairPop(20,z,44);
    }
    pairPop(19,v,43);pairPop(19,u,42);
   }
  }
  return false;
 }
 function outside(){
  O.On++;if(stop()){O.c=true;return true;}
  let k=999,u=-1,opts=null,nn=0;
  for(let a=6;a<17;a++)if(dg[a]<cap[a]){
   const d=cap[a]-dg[a],C=[];for(let b=6;b<17;b++)if(a!==b&&dg[b]<cap[b]&&!(mask[a-6]&mask[b-6])&&safe(a,b))C.push(b);
   const l=C.length;if(l<d)return false;
   const w=d===1?l:d===2?l*(l-1)/2:l*(l-1)*(l-2)/6;
   if(w<k){k=w;u=a;opts=C;nn=d;}
  }
  if(u<0)return leaf();
  function row(q,n){
   if(!n)return outside();
   for(let j=q;j<=opts.length-n;j++){
    const v=opts[j];if(!dg[v]&&mask.slice(0,v-6).some((m,i)=>m===mask[v-6]&&cap[i+6]===cap[v]&&i+6!==u&&!dg[i+6]))continue;
    if(!safe(u,v))continue;
    add(u,v);if(row(j+1,n-1))return true;un(u,v);
   }
   return false;
  }
  return row(0,nn);
 }
 function P(u){
  O.P++;if(stop()){O.c=true;return true;}
  if(u===6)return outside();
  const k=cap[u]-dg[u],b=u<3?1:2;
  function row(j,n){
   if(!n)return P(u+1);
   for(let v=j;v<=17-n;v++){
    if(!(mask[v-6]&b)||use[v]&b)continue;
    if(!dg[v]&&mask.slice(0,v-6).some((m,i)=>m===mask[v-6]&&cap[i+6]===cap[v]&&!dg[i+6]))continue;
    if(!safe(u,v))continue;
    use[v]|=b;add(u,v);if(row(v+1,n-1))return true;un(u,v);use[v]^=b;
   }
   return false;
  }
  return row(6,k);
 }
 P(0);O.ms=Date.now()-start;return O;
}

const rows=[["A",2,29,44653,9756,1444,0,0,502927],["A",3,26,16888,2832,528,0,0,203851],["A",4,13,2448,144,0,0,0,31059],["B",1,21,18842,3984,11632,0,0,225528],["B",2,40,30955,7404,21916,0,0,350859],["B",3,43,22996,5728,15792,16,32,259784],["B",4,24,7384,1440,3392,0,0,82486]],fields=["P","On","H","root","base","pair","queries"];
const [a,t]=process.argv.slice(2),j=t===undefined?null:Number(t);
const todo=a===undefined?rows:rows.filter(r=>r[0]===a&&r[1]===j);
if(!todo.length)throw Error("Use A 2..4, B 1..4, or omit arguments.");
for(const rr of todo){
 const q=solve(rr[0],rr[1],14000,600000);console.log(JSON.stringify(q));
 if(q.c||q.w){process.exitCode=2;break;}
 if(JSON.stringify(fields.map(k=>q[k]))!==JSON.stringify(rr.slice(2)))throw Error("receipt mismatch");
}
