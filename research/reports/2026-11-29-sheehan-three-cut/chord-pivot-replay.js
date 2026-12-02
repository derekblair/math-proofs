"use strict";
function assert(x,m){if(!x)throw Error(m);}
const range=n=>Array.from({length:n},(_,i)=>i);
function parity(x){let p=0;for(;x;x&=x-1)p^=1;return p;}
function rank(A,d){
 let k=0;A=A.slice();
 for(let j=0;j<d;j++){
  const p=A.findIndex((x,i)=>i>=k&&x>>j&1);
  if(p<0)continue;
  [A[k],A[p]]=[A[p],A[k]];
  for(let i=k+1;i<A.length;i++)if(A[i]>>j&1)A[i]^=A[k];
  k++;
 }
 return k;
}
function graph(word,n){
 const s=[],t=[];
 word.forEach((x,j)=>{if(s[x]===undefined)s[x]=j;else t[x]=j;});
 const A=Array(n).fill(0);
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
   if((s[i]<s[j]&&s[j]<t[i])===(s[i]<t[j]&&t[j]<t[i]))continue;
   A[i]|=1<<j;A[j]|=1<<i;
 }
 return A;
}
function local(word,u){
 const a=word.indexOf(u),b=word.lastIndexOf(u);
 return word.slice(0,a+1).concat(word.slice(a+1,b).reverse(),word.slice(b));
}
function trim(word,wipe,n){
 const left=range(n).filter(i=>!wipe.includes(i));
 return word.filter(i=>!wipe.includes(i)).map(i=>left.indexOf(i));
}
function removeGraph(A,gone,op){
 const left=range(A.length).filter(i=>!gone.includes(i));
 return left.map(x=>left.reduce((r,y,j)=>r|((x===y?0:(A[x]>>y&1)^op(x,y))<<j),0));
}
function originalNullity(A){return A.length-rank(A.map((r,j)=>r^(parity(r)<<j)),A.length);}
const total={diagrams:0,oddSteps:0,evenSteps:0,blockingTwin:0,cancellingTwin:0};
function reduce(word,n) {
 let A=graph(word,n), nullity=originalNullity(A);
 while(A.some(Boolean)){
  let odd=A.findIndex(x=>parity(x));
  if(odd>=0) {
    const N=A[odd], expect=removeGraph(A,[odd],(x,y)=>(N>>x&1)&(N>>y&1));
    word=trim(local(word,odd),[odd],n);n--;
    A=graph(word,n);
    assert(A.join()===expect.join(),'odd local graph rule');
    total.oddSteps++;
  } else {
    const u=A.findIndex(x=>x),v=31-Math.clz32(A[u]&-A[u]);
    const a=A[u],b=A[v],expected=removeGraph(A,[u,v],(x,y)=>
      ((a>>x&1)&(b>>y&1))^((b>>x&1)&(a>>y&1)));
    word=trim(local(local(local(word,u),v),u),[u,v],n);n-=2;
    A=graph(word,n);
    assert(A.join()===expected.join(),'even local graph rule');
    assert(A.every(x=>!parity(x)),'Eulerian elimination');
    total.evenSteps++;
  }
  assert(originalNullity(A)===nullity,'nullity changed under elimination');
 }
 assert(A.length===nullity,'final isolated count');
}
function twins(A) {
 const n=A.length,L=originalNullity(A);
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
  const t=A[i]>>j&1, d=parity(A[i]);
  if((A[i]^A[j])&~((1<<i)|(1<<j)))continue;
  if(d===t){
    if(n>2){assert(L>1,'blocking twins passed');total.blockingTwin++;}
  }else{
    assert(originalNullity(removeGraph(A,[i,j],()=>0))===L,'cancelling twins changed nullity');
    total.cancellingTwin++;
  }
 }
}
for(let n=1;n<=7;n++){
 const w=Array(2*n).fill(-1);
 function rec(next){
  if(next===n){const A=graph(w,n);twins(A);reduce(w,n);total.diagrams++;return;}
  const x=w.indexOf(-1);w[x]=next;
  for(let y=x+1;y<w.length;y++)if(w[y]<0){w[y]=next;rec(next+1);w[y]=-1;}
  w[x]=-1;
 }
 rec(0);
}
console.log(JSON.stringify(total));

function dense(p,q) {
 const k=p+q,m=k+4,n=2*m,range=n=>Array.from({length:n},(_,i)=>i);
 const word=[...range(p),...range(q).map(i=>i+p),...range(p).reverse(),...range(q).map(i=>i+p).reverse()];
 const B=range(k).map(j=>[word.indexOf(j),word.lastIndexOf(j)]);
 const crossing=([a,b],[c,d])=>((a<c&&c<b)!==(a<d&&d<b));
 if(!B.every((e,i)=>B.every((f,j)=>i===j||crossing(e,f)===((i<p)!==(j<p)))))throw Error("not complete bipartite");
 if(!B.every(([a,b])=>(a-b)%2===0))throw Error("same-shore constraint");
 const red=range(n).map(i=>[i,(i+1)%n]),cuts=new Set(B.flat().filter(i=>i%2===0));
 const alt=red.filter(([u])=>!cuts.has(u)).concat(B);
 if(!alt.some(([a,b])=>a===n-1&&b===0))throw Error('lost protected edge');
 const check=(E,V)=>{
  const a=new Map(V.map(v=>[v,[]]));
  for(const [u,v] of E){a.get(u).push(v);a.get(v).push(u);}
  if(![...a.values()].every(d=>d.length===2))throw Error("not 2 regular");
  const vis=new Set([V[0]]), Q=[V[0]];
  for(const u of Q)for(const v of a.get(u))if(!vis.has(v)){vis.add(v);Q.push(v);}
  if(vis.size!==V.length)throw Error("not connected");
  return Q.length;
 };
 const blueA=B.filter(e=>!(e[0]%2)).flat().concat(2*k);
 const tailA=[2*k+2,2*k+4,2*k+6],blueB=B.filter(e=>e[0]%2).flat().concat(range(4).map(i=>2*k+2*i+1));
 const blueCombined=[blueA,tailA,blueB].flatMap(R=>R.map((x,i)=>[x,R[(i+1)%R.length]]));
 const keys=new Set(blueCombined.map(([x,y])=>[x,y].sort((a,b)=>a-b).join()));
 if(new Set(blueCombined.flat()).size!==n||!B.every(e=>keys.has(e.join())))throw Error("not original blue factor");
 check(alt,range(n)); check(red.filter(([u])=>cuts.has(u)).concat(B),range(2*k));
 return {p,q,n,k};
}

console.log(JSON.stringify([dense(3,3),dense(3,7),dense(5,9),dense(13,19)]));
