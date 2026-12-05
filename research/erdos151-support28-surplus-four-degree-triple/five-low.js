'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs');
const cat={tableau:{},reduced:{}};
const pc=x=>x.toString(2).replaceAll('0','').length;
for(const f of [8,9,10]){
 const R=JSON.parse(fs.readFileSync(process.argv[2]+'/ATLAS-'+f+'.log'));
 cat.tableau[f]=R.types.filter(t=>t.maxThreshold==='inf'||t.maxThreshold>4-2*(f-8)).map(t=>t.adj);
 if(f>8)cat.reduced[f]=cat.tableau[f].filter(A=>!A.some((a,i)=>pc(a)===4&&A.some((b,j)=>i<j&&pc(b)===4&&pc(a&b)>=13-f)));
}
assert.deepEqual([8,9,10].map(f=>cat.tableau[f].length),[7,53,567]);
assert.deepEqual([9,10].map(f=>cat.reduced[f].length),[49,384]);
const {reduced,tableau}=cat;
const pop=x=>x.toString(2).replaceAll('0','').length;
const pos=x=>Array.from({length:10},(_,i)=>i).filter(i=>x>>i&1);
const bit=(row,i,j)=>row[i]>>j&1;
const sub=(r,h,l)=>r.filter(A=>A.filter(v=>pop(v)===4).length===h&&A.filter(v=>pop(v)===2).length===l);
const adjacent=(A,s)=>s.some((i,k)=>s.slice(k+1).some(j=>bit(A,i,j)));
const high=A=>A.map((r,i)=>[r,i]).filter(([r])=>pop(r)===4).map(x=>x[1]);
const Arows=sub(reduced[9],3,0).filter(row=>adjacent(row,high(row)));
const Crows=sub(reduced[10],2,0).filter(row=>adjacent(row,high(row)));
assert.deepEqual(Arows,[[240,176,448,448,259,259,13,15,60]]);
assert.equal(Crows.length,5);
assert.equal(sub(reduced[9],1,0).length,2);
const [Arow]=Arows, [low2]=sub(tableau[8],0,2), [hi2]=sub(tableau[8],2,2);
assert.deepEqual(low2,[168,112,224,65,130,7,14,21]);
assert.deepEqual(hi2,[112,112,192,192,131,131,15,60]);
assert.deepEqual(high(Arow),[0,7,8]);
assert(Arow[4]===Arow[5]&&Arow[2]===Arow[3]);
const aPairs=pos(Arow[0]).filter(i=>i!==7).flatMap(x=>pos(Arow[7]).filter(i=>i!==0&&!bit(Arow,x,i)).map(y=>[x===5?4:x,y===3?2:y]));
assert.deepEqual([...new Set(aPairs.map(String))],['4,2','6,1']);
const rows=[];
for(const row of Crows)for(const p of high(row)){
 const q=high(row).find(i=>i!==p);
 for(const x of pos(row[p]).filter(i=>i!==q))for(const y of pos(row[q]).filter(i=>i!==p)){
  if(x===y||bit(row,x,y))continue;
  const P=pos(row[p]).filter(i=>i!==q&&i!==x),Q=pos(row[q]).filter(i=>i!==p&&i!==y);
  const known=new Set([p,q,x,y,...P,...Q]),rest=Array.from({length:10},(_,i)=>i).filter(i=>!known.has(i));
  assert.equal(rest.length,2);
  const xS=pos(row[x]).filter(i=>i!==p),yS=pos(row[y]).filter(i=>i!==q);
  for(const v of xS.filter(i=>rest.includes(i)))for(const w of yS.filter(i=>rest.includes(i))){
   if(v===w||xS.includes(w)||yS.includes(v)||bit(row,v,w))continue;
   rows.push({row,p,q,x,y,P,Q,rest,xS,yS,v,w});
  }
 }
}
assert.equal(rows.length,8);
const initial=[];
for(const k of rows)for(const [x,y] of [[4,2],[6,1]]){
 const p=0,q=7,B=8,z=15,A=16,C=17;
 const cm=[],Aset=Array.from({length:9},(_,i)=>i);
 for(const [i,j] of [[k.p,p],[k.q,q],[k.x,x],[k.y,y]])cm[i]=j;
 let next=9;for(let i=0;i<10;i++)if(cm[i]===undefined)cm[i]=next++;
 const P=pos(Arow[p]).filter(i=>i!==q&&i!==x),Q=pos(Arow[q]).filter(i=>i!==p&&i!==y);
 const X=pos(Arow[x]).filter(i=>i!==p),Y=pos(Arow[y]).filter(i=>i!==q);
 for(const ux of X.filter(v=>v!==B))for(const uy of Y.filter(v=>v!==B)){
  assert(Q.includes(ux)&&P.includes(uy)&&!bit(Arow,ux,uy));
  const rx=X.find(i=>i!==ux),ry=Y.find(i=>i!==uy),vx=cm[k.v],vy=cm[k.w],wx=cm[k.xS.find(i=>i!==k.v)],wy=cm[k.yS.find(i=>i!==k.w)];
  const E=Array.from({length:18},()=>Array(18).fill(-1));let ok=true;
  const add=(a,b,e)=>{if(a===b&&e||E[a][b]>=0&&E[a][b]!==e)ok=false;else E[a][b]=E[b][a]=e;};
  const chart=(c,map,row)=>{if(new Set(map).size!==map.length||map.includes(c)){ok=false;return}
   for(let i=0;i<map.length;i++){add(c,map[i],1);for(let j=0;j<i;j++)add(map[i],map[j],bit(row,i,j));}
   for(let j=0;j<18;j++)if(j!==c&&!map.includes(j))add(c,j,0);
  };
  chart(A,Aset,Arow);chart(C,cm,k.row);
  chart(p,[...P,q,x,...k.P.map(i=>cm[i]),A,C],hi2);
  chart(q,[...Q,p,y,...k.Q.map(i=>cm[i]),A,C],hi2);
  chart(x,[A,vx,wx,p,z,rx,C,ux],low2);chart(y,[A,vy,wy,q,z,ry,C,uy],low2);
  add(ux,vy,1);add(uy,vx,1);add(ux,uy,0);add(vx,vy,0);
  if(ok)initial.push({x,y,k,E,keys:{p,q,A,C,z,B}});
 }
}
assert.equal(initial.length,40);
const propagate=(data,cat)=>{
const pop=x=>x.toString(2).replaceAll("0","").length, {E,keys:k}=data, N=E.length;
const du=Array.from({length:N},(_,i)=>!data.control&&(i===k.A||i===k.B)?9:!data.control&&i===k.C?10:8), all=Array.from({length:N},(_,i)=>i);
const edge=(a,b)=>[a,b].sort((a,b)=>a-b).join();
const highs=new Set([[k.A,k.B],[k.A,k.p],[k.A,k.q],[k.C,k.p],[k.C,k.q]].map(x=>edge(...x)));
const lows=new Set([[k.p,k.q],[k.p,data.x],[k.q,data.y],[k.z,data.x],[k.z,data.y]].map(x=>edge(...x)));
const ct=(a,b)=>highs.has(edge(a,b))?4:lows.has(edge(a,b))?2:3;
if(data.control){highs.clear();lows.clear();}
let updates=0, leaves=0, why="";
function add(a,b,d){if(E[a][b]===d)return true;if(E[a][b]>=0){why="conflict";return false}E[a][b]=E[b][a]=d;updates++;return true;}
for(let t=0;t<100;t++){
 const old=updates;
 for(const a of all) {
  const ns=all.filter(i=>E[a][i]===1);if(ns.length>du[a])return {ok:false,why:"degree "+a,leaves};
  if(ns.length===du[a])for(const b of all)if(b!==a&&!ns.includes(b)&&!add(a,b,0))return {ok:false,why:"deg completion",leaves};
  for(const b of ns) {
   const want=ct(a,b), common=ns.filter(v=>E[b][v]===1);if(common.length>want)return {ok:false,why:"codeg "+a+","+b,leaves};
   if(common.length===want)for(const v of ns)if(v!==b&&!common.includes(v)&&!add(b,v,0))return {ok:false,why:"full book",leaves};
   if(ns.length===du[a]) {
    const opts=ns.filter(v=>v!==b&&E[b][v]!==0);
    if(opts.length<want)return {ok:false,why:"low book "+a+","+b,leaves};
    if(opts.length===want)for(const v of opts)if(!add(b,v,1))return {ok:false,why:"forced book",leaves};
   }
  }
  const hh=all.filter(b=>highs.has(edge(a,b))).length,ll=all.filter(b=>lows.has(edge(a,b))).length;
  const rows=(du[a]===8?cat.tableau[8]:cat.reduced[du[a]]).filter(R=>R.filter(v=>pop(v)===4).length===hh&&R.filter(v=>pop(v)===2).length===ll);
  const joins=[]; let models=0;
  for(const row of rows) {
   const sets=ns.map(v=>row.reduce((s,r,j)=>s|(pop(r)===ct(a,v)?1<<j:0),0));
   const used=Array(ns.length).fill(-1);
   function rec(mask,done){
    if(done===ns.length){
     models++;leaves++;
     for(let i=0;i<ns.length;i++)for(let j=0;j<i;j++){const h=i*ns.length+j;joins[h]=(joins[h]??0)|(1<<(row[used[i]]>>used[j]&1))}
     return;
    }
    let b=sets.length, val=0,best=11;
    for(let i=0;i<ns.length;i++)if(used[i]<0){
     let o=sets[i]&~mask;
     for(let j=0;j<ns.length;j++)if(used[j]>=0&&E[ns[i]][ns[j]]>=0)o&=E[ns[i]][ns[j]]===1?row[used[j]]:~row[used[j]];
     const c=pop(o);if(c<best){best=c;val=o;b=i;if(!c)return}
    }
    for(;val;val&=val-1){const k=val&-val;used[b]=31-Math.clz32(k);rec(mask|k,done+1);used[b]=-1;}
   }
   rec(0,0);
  }
  if(!models)return {ok:false,why:"local "+a,leaves};
  for(let i=0;i<ns.length;i++)for(let j=0;j<i;j++)if(E[ns[i]][ns[j]]<0&&joins[i*ns.length+j]!==3&&!add(ns[i],ns[j],joins[i*ns.length+j]===2?1:0))return {ok:false,why:"local conflict",leaves};
 }
 if(old===updates)return {ok:true,E,leaves};
}
throw Error("undetermined");};
const reasons={};
for(const d of initial){
 const x=propagate(d,cat);
 assert.equal(x.ok,false);
 const why=x.why.replace(/ [0-9]+(,[0-9]+)?$/,'');
 reasons[why]=(reasons[why]??0)+1;
}
function fano(){
 const lines=new Map();
 for(let a=1;a<=7;a++)for(let b=a+1;b<=7;b++){
  const x=[a,b,a^b].sort((a,b)=>a-b);lines.set(x.join(','),x);
 }
 const V=[...lines.values()].flatMap(L=>L.map(p=>[p,L]));
 return V.map(([p,L])=>V.map(([q,M])=>Number(!L.includes(q)&&!M.includes(p))));
}
const F=fano();
assert.equal(F.length,21);
assert(F.every(row=>row.reduce((s,x)=>s+x,0)===8));
assert(F.every((row,i)=>row.every((e,j)=>!e||F[i].reduce((s,b,k)=>s+b*F[j][k],0)===3)));
for(const k of [14,18,21]){
 const E=F.slice(0,k).map(a=>a.slice(0,k));
 assert.equal(propagate({E,keys:{},control:true},cat).ok,true);
}
console.log('terminal C templates',rows.length,'compatible A/C/p/q/x/y seeds',initial.length);
console.log('all terminal seeds rejected:',JSON.stringify(Object.entries(reasons).sort()));
console.log('Fano flag induced positive controls on 14, 18, and 21 vertices preserved');
