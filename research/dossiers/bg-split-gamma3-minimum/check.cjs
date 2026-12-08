'use strict';
const enumerate = (C,maxRows)=>{
const M=(1<<C)-1,pop=n=>{let s=0;for(;n;n&=n-1)s++;return s;};
const pairs=Array.from({length:M},(_,i)=>i+1).filter(m=>pop(m)===2);
const rows=Array.from({length:M},(_,i)=>i+1).filter(m=>pop(m)>=2 && pop(m)<=C-3).sort((a,b)=>pop(b)-pop(a)||a-b);
const masks=rows.map(m=>pairs.reduce((s,q,i)=>s|((q&m)===q?1<<i:0),0));
const avail=pairs.map((_,i)=>masks.flatMap((x,j)=>x>>i&1?[j]:[]));
const all=(1<<pairs.length)-1,hist={},selected=[], samples=[];let calls=0,nonminimal=0;
const excluded=Array(rows.length).fill(false);
function f(c){
calls++;
if(c===all){
  for(const r of selected){
    let union=0;for(const s of selected)if(r!==s)union|=masks[s];
    const privateMask=masks[r]&~union;
    let verts=0;for(let p=0;p<pairs.length;p++)if(privateMask>>p&1)verts|=pairs[p];
    if(verts!==rows[r]){nonminimal++;return;}
  }
  hist[selected.length]=(hist[selected.length]??0)+1;
  samples.push(selected.map(j=>rows[j]));
  return;
}
const k=maxRows-selected.length;if(!k)return;
const missing=all^c;
if(pop(missing)>k*((C-3)*(C-4)/2))return;
let list=null;
for(let p=0;p<pairs.length;p++)if(missing>>p&1){
  const candidate=avail[p].filter(j=>!excluded[j]&&selected.every(i=>(rows[i]|rows[j])!==M));
  if(!candidate.length)return;
  if(!list||candidate.length<list.length)list=candidate;
}
for(const j of list){selected.push(j);f(c|masks[j]);selected.pop();excluded[j]=true;}
for(const j of list)excluded[j]=false;
}
f(0);
return {C,maxRows,calls,nonminimal,hist,samples};
};
const complete = q=>{
const {C,maxRows:L,samples}=q, M=(1<<C)-1,H=(1<<L)-1,A=(1<<(C+L))-1,CM=A^H;
const sets=new Set(samples.map(ms=>[...ms].sort((a,b)=>a-b).join(","))), keys=new Set(sets); if(sets.size!==samples.length)throw Error("duplicate profile");
const mts=[];function perm(a,m){if(!m){const map=[0];for(let j=1;j<=M;j++){const b=j&-j;map[j]=map[j^b]|(1<<a[31-Math.clz32(b)]);}mts.push(map);return;}for(let k=m;k;k&=k-1){const b=k&-k;perm([...a,31-Math.clz32(b)],m^b);}}perm([],M);
const ps=[];function part(i,h,b){if(i===L){ps.push([...b]);return;}for(let j=0;j<Math.min(h+1,3);j++){b[j]|=1<<i;part(i+1,Math.max(h,j+1),b);b[j]^=1<<i;}}part(0,0,[0,0,0]);
const count={},out=[];
for(const str of keys){
  if(!sets.has(str))continue;
  const f=str.split(",").map(Number);let orbit=0;
  for(const map of mts){const t=f.map(v=>map[v]).sort((a,b)=>a-b).join(",");if(sets.delete(t))orbit++;}
  const g=[...f,...Array(L-f.length).fill(0)];const I=g.map(x=>M^x);
  const B=I.map((x,i)=>(x<<L)|(1<<i));const ms=[];
  for(let j=0;j<C;j++)ms.push(I.reduce((s,m,i)=>s|((m>>j&1)?1<<i:0),0));
  for(let j=0;j<C;j++)B.push(CM|ms[j]);
  let cert=null;
  for(const p of ps){
    const grp=p.map((x,j)=>x);
    let ok=true;
    for(let i=0;i<L;i++)for(let j=0;j<i;j++)if((B[i]|B[j]|p.find(v=>v>>i&1)|p.find(v=>v>>j&1))===A)ok=false;
    if(!ok)continue;
    const opts=ms.map(m=>p.flatMap((b,j)=>p.every(x=>(m|b|x)!==H)?[j]:[]));
    if(opts.some(z=>!z.length))continue;
    const order=opts.map((_,j)=>j).sort((a,b)=>opts[a].length-opts[b].length);
    const seen=[];
    function solve(k){
      if(k===C)return true;
      const j=order[k];for(const c of opts[j]){const m=ms[j]|p[c];if(seen.some(x=>(x|m)===H))continue;seen.push(m);grp[c]|=1<<(L+j);if(solve(k+1))return true;grp[c]^=1<<(L+j);seen.pop();}
      return false;
    }
    if(solve(0)){
      const E=B.map((x,i)=>x|grp.find(v=>v>>i&1));
      for(let i=0;i<L+C;i++)for(let j=0;j<i;j++)if((E[i]|E[j])===A)throw Error("bad certificate");
      if((grp[0]|grp[1]|grp[2])!==A)throw Error("bad partition");cert=[...grp];break;
    }
  }
  const v=count[f.length]??={orbits:0,labeled:0,passedOrbits:0,passedLabeled:0};
  v.orbits++;v.labeled+=orbit;if(cert){v.passedOrbits++;v.passedLabeled+=orbit;}out.push({f,orbit,cert});
}
return {C,L,count,leafPartitions:ps.length,permutations:mts.length,residual:out.filter(x=>!x.cert),out};
};
const results = [[6,7],[6,8],[7,7]].map(([C,L])=>{const e=enumerate(C,L);const c=complete(e);if(c.residual.length)throw Error(JSON.stringify(c.residual));return {calls:e.calls,nonminimal:e.nonminimal,hist:e.hist,...c};});
console.log(JSON.stringify(results,null,2));
