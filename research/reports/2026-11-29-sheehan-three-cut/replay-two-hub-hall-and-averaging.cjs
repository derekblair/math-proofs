"use strict";
function roots(F,s,r,w,selected){
 const n=F.flat().length,a=n,b=n+1,cy=p=>p.map((x,i)=>[x,p[(i+1)%p.length]]),eq=(a,b,c,d)=>a===c&&b===d||a===d&&b===c;
 const core=cy([...Array(n).keys()]).filter(([x,y])=>!eq(x,y,s,r)).concat(F.flatMap(cy).filter(([x,y])=>!eq(x,y,s,w)&&!selected.some(e=>eq(x,y,...e))));
 const all=[[a,b],[a,r],[a,w],[b,s],...selected.map(([_,y])=>[b,y]),...core],N=n+2;
 const V=[...Array(N).keys()],E=all.length;
 if(E!==2*(N-1))throw Error("bad setup");
 const rem=V.map(x=>all.filter(e=>e.includes(x)).length);
 const red=V.map(x=>x===s||x===b?1:2),color=[];
 let good=0,bad=0,patterns={};
 function tree(c){
  const D=[...V];const get=x=>D[x]===x?x:D[x]=get(D[x]);
  let i=0;for(const [a,b] of all){if(color[i++]!==c)continue;
   const x=get(a),y=get(b);if(x===y)return false;D[x]=y}
  return V.every(x=>get(x)===get(0));
 }
 function go(i){
  if(i===E){if(!tree(0)||!tree(1))return;
   if(color[0]===1){good++;return}
   bad++;
   let j=all.slice(4,4+selected.length).findIndex((_,j)=>color[4+j]===1);
   const p=selected[j][1];const R=core.filter((_,j)=>color[j+4+selected.length]===1);
   const avoid=new Set([s]),Q=[s];
   for(let k=0;k<Q.length;k++)for(const [x,y]of R){const z=Q[k]===x?y:Q[k]===y?x:-1;if(z>=0&&!avoid.has(z)){avoid.add(z);Q.push(z)}}
   const id=(avoid.has(r)?"r":"w")+":"+p;patterns[id]=(patterns[id]||0)+1;
   return
  }
  const [x,y]=all[i];rem[x]--;rem[y]--;
  for(let c=0;c<=1;c++){
   red[x]-=c;red[y]-=c;
   if(red[x]>=0&&red[y]>=0&&red[x]<=rem[x]&&red[y]<=rem[y]){color[i]=c;go(i+1)}
   red[x]+=c;red[y]+=c;
  }
  rem[x]++;rem[y]++;
 }
 go(0);return {good,bad,patterns};
}
function avg(F,s,r,w){
 const k=F.findIndex(C=>C.includes(s)),rows=[];
 const R=F.filter((_,i)=>i!==k).map(C=>C.map((x,i)=>[x,C[(i+1)%C.length]]).filter(e=>!e.includes(r)));
 function gen(i,L){if(i===R.length){rows.push({L,...roots(F,s,r,w,L)});return}for(const a of R[i])gen(i+1,[...L,a])}
 gen(0,[]);return rows;
}

function sanity(F,H,expected){
 const n=F.flat().length,V=[...Array(n).keys()],cycle=p=>p.map((x,i)=>[x,p[(i+1)%p.length]]),e=(x,y)=>Math.min(x,y)*n+Math.max(x,y),code=([x,y])=>e(x,y);
 const R=cycle(V),B=F.flatMap(cycle),G=R.concat(B),Hset=new Set(cycle(H).map(code));
 if(new Set(G.map(code)).size!==2*n||new Set(H).size!==n||[...Hset].some(x=>!G.map(code).includes(x)))throw Error("not literal simple quartic / alternate");
 const bAdj=V.map(()=>[]);for(const [x,y] of G)if(!Hset.has(e(x,y))){bAdj[x].push(y);bAdj[y].push(x)}
 const id=V.map(()=>-1),cp=[];
 for(const v of V)if(id[v]<0){const a=[v];id[v]=cp.length;for(let i=0;i<a.length;i++)for(const u of bAdj[a[i]])if(id[u]<0){id[u]=id[v];a.push(u)}cp.push(a)}
 if(cp.map(a=>a.slice().sort((x,y)=>x-y).join(",")).join(";")!==expected)throw Error("wrong complement");
 let local=0,nonempty=0,hall=0;
 for(const s of V){
  const C=F.find(c=>c.includes(s)),U=cycle(C).filter(q=>q.includes(s)).map(q=>q.find(x=>x!==s));
  for(const r of [(s+1)%n,(s+n-1)%n])for(const w of U){
   if(Hset.has(e(s,r))===Hset.has(e(s,w)))continue;
   local++;
   const rem=F.filter(a=>a!==C).map(c=>cycle(c).filter(q=>!q.includes(r)&&!Hset.has(code(q))).map(([x])=>id[x]));
   if(rem.some(a=>a.length===0))continue;
   nonempty++;
   function choose(j,S){if(j===rem.length)return S.size===cp.length;for(const x of rem[j])if(choose(j+1,new Set([...S,x])))return true;return false}
   if(choose(0,new Set([id[s]])))hall++;
  }
 }
 return {local,nonempty,hall,cp};
}
const Fs=[[0,3,6],[1,4,7],[2,5,8]];
const n=9;
const totals=[1,8].flatMap(r=>[3,6].map(w=>avg(Fs,0,r,w).reduce((p,y)=>p+y.bad,0)));
if(totals.join(",")!=="11,9,13,10")throw Error("root averaging");
const F2=[[0,2,4],[1,6,8],[3,5,7]];
const agg=Array.from({length:8},(_,m)=>{
 const F=F2.map((c,i)=>m>>i&1?[...c].reverse():c);let total=0,roster=0;
 for(let s=0;s<n;s++)for(const r of [(s+1)%n,(s+n-1)%n])for(const w of F.find(c=>c.includes(s)).filter(x=>x!==s)){
   const q=avg(F,s,r,w);roster+=q.length;for(const x of q)total+=x.bad;
 }
 if(roster!==108)throw Error("not 108");
 return total;
});
if(agg.join(",")!=="372,390,390,390,390,390,390,372")throw Error("global averaging");
const H=[0,10,2,3,1,12,11,6,7,8,9,5,4,13];
const Fh=[[3,1,12],[0,2,10],[13,4,7],[11,6,8,5,9]];
const h=sanity(Fh,H,"0,1,2;3,4,7,12,13;5,6,8;9,10,11");
if(h.local!==36||h.nonempty!==23||h.hall!==0)throw Error("Hall");
console.log({totals,aggregate:agg,hall:h});

function allSubsetCounter(F,s,r,w,skipR){
 const E=F.filter(x=>!x.includes(s)).flatMap(c=>c.map((x,i)=>[x,c[(i+1)%c.length]])).filter(e=>!skipR||!e.includes(r));
 let sums=[0,0];
 for(let m=0;m<1<<E.length;m++){
  const {good,bad}=roots(F,s,r,w,E.filter((_,j)=>m>>j&1));
  sums[0]+=good;sums[1]+=bad;
 }
 return sums;
}
const allSubsets=[false,true].map(x=>allSubsetCounter(Fs,0,1,3,x));
if(allSubsets.map(x=>x.join(",")).join(";")!=="295,243;113,61")throw Error("all-subsets");
console.log({allSubsets});
