'use strict';
const enumerate = (C,L)=>{
const top=(1<<C)-1,p=x=>{let k=0;for(;x;x&=x-1)k++;return k;};
const req=Array.from({length:top},(_,i)=>i+1).filter(x=>p(x)===C-3);
const S=Array.from({length:top},(_,i)=>i+1).filter(x=>p(x)>=2&&p(x)<=C-3).sort((a,b)=>p(a)-p(b)||a-b);
const co=S.map(s=>req.reduce((a,t,i)=>a|((s&t)===s?1n<<BigInt(i):0n),0n));
const idx=req.map((_,j)=>co.map((x,i)=>x>>BigInt(j)&1n?i:-1).filter(i=>i>=0));
const all=(1n<<BigInt(req.length))-1n,xs=[],outs=[],exc=Array(S.length).fill(false),hist={};
let calls=0;
function run(c,u){
 calls++;
 if(c===all){const a=xs.map(i=>S[i]).sort((a,b)=>a-b);outs.push(a);hist[a.length]=(hist[a.length]??0)+1;return;}
 if(xs.length===L)return;
 const rem=all^c;
 let n=0;for(let x=rem;x;x&=x-1n)n++;
 const max=(C-2)*(C-3)*(C-4)/6;if(n>max*(L-xs.length))return;
 let list=null;
 for(let j=0;j<req.length;j++)if(rem>>BigInt(j)&1n){
   const a=idx[j].filter(i=>!exc[i]&&u.every(v=>(v&~co[i])!==0n));
   if(!a.length)return;if(!list||a.length<list.length)list=a;
 }
 for(const i of list){xs.push(i);run(c|co[i],[...u.map(x=>x&~co[i]),co[i]&~c]);xs.pop();exc[i]=true;}
 for(const i of list)exc[i]=false;
}
run(0n,[]);const unique=new Set(outs.map(x=>x.join(",")));
if(unique.size!==outs.length)throw Error("duplicates");
return {C,L,hist,calls,outs};
};
const complete = (z,L)=>{
const {C,outs}=z,N=C+L,F=(1<<L)-1,V=(1<<N)-1,CM=V^F,M=(1<<C)-1;
const cases=new Set(outs.filter(x=>x.length<=L).map(x=>x.join(","))),pending=new Set(cases);
const perms=[];function perm(a,m){if(!m){const p=[0];for(let j=1;j<=M;j++){const b=j&-j;p.push(p[j^b]|1<<a[31-Math.clz32(b)]);}perms.push(p);return;}for(let x=m;x;x&=x-1){const b=x&-x;perm([...a,31-Math.clz32(b)],m^b);}}perm([],M);
const parts=[];function pt(i,k,a){if(i===L){parts.push([...a]);return;}for(let j=0;j<Math.min(4,k+1);j++){a[j]|=1<<i;pt(i+1,Math.max(k,j+1),a);a[j]^=1<<i;}}pt(0,0,[0,0,0,0]);parts.sort((a,b)=>b.filter(Boolean).length-a.filter(Boolean).length);
const out=[];
for(const k of cases){
 if(!pending.has(k))continue;
 const s=k.split(",").map(Number).sort((a,b)=>a-b);
 let size=0;for(const p of perms){const a=s.map(x=>p[x]).sort((a,b)=>a-b).join(",");if(pending.delete(a))size++;}
 const S=[...s,...Array(L-s.length).fill(M)], ms=Array.from({length:C},(_,c)=>S.reduce((a,x,i)=>a+(x>>c&1?1<<i:0),0));
 const B=[...S.map((x,i)=>(x<<L)|1<<i),...ms.map(m=>CM|m)];
 let truly4=false;for(let i=0;i<N;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){if((B[i]|B[j]|B[k])===V)throw Error("bad original triple");for(let h=0;h<k;h++)if((B[i]|B[j]|B[k]|B[h])===V)truly4=true;}
 if(!truly4)throw Error("non4");
 let cert=null;
 for(const g of parts){
  const Ls=Array.from({length:L},(_,i)=>g.find(x=>x>>i&1));
  const gp=g.filter(Boolean);
  const opts=ms.map(m=>g.flatMap((x,j)=>{
     const a=m|x;for(let u=0;u<L;u++)for(let v=0;v<u;v++)if((a|Ls[u]|Ls[v])===F)return [];
     return [[a,j]];
  }));
  if(opts.some(o=>!o.length))continue;
  const order=opts.map((_,i)=>i).sort((i,j)=>opts[i].length-opts[j].length);
  const es=[],G=[...g];
  const verify=()=>{const E=B.map((x,i)=>x|G.find(v=>v>>i&1));for(let i=0;i<N;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)if((E[i]|E[j]|E[k])===V)return false;return true;};
  function rec(q){
   if(q===C)return verify();
   const i=order[q];
   for(const [a,j] of opts[i]){
    if(es.some(x=>gp.some(y=>(x|y|a)===F)))continue;
    let ok=true;for(let u=0;u<es.length;u++)for(let v=0;v<u;v++)if((a|es[u]|es[v])===F)ok=false;
    if(!ok)continue;G[j]|=1<<(L+i);es.push(a);if(rec(q+1))return true;es.pop();G[j]^=1<<(L+i);
   }return false;
  }
  if(rec(0)){cert=[...G];break;}
 }
 out.push({s,size,cert});
}
return {C,L,cases:cases.size,orbits:out.length,pass:out.filter(o=>o.cert).length,fail:out.filter(o=>!o.cert),out};
};
const e6=enumerate(6,8),e7=enumerate(7,7);
const r=[complete(e6,7),complete(e6,8),complete(e7,7)];
if(r.reduce((s,q)=>s+q.cases,0)!==69262||r.reduce((s,q)=>s+q.orbits,0)!==53||r.some(q=>q.fail.length))throw Error('census mismatch');
console.log(JSON.stringify({enum:[e6,e7].map(({outs,...x})=>x),r},null,2));
