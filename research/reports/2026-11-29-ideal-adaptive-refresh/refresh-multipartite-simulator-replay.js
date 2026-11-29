'use strict';
const assert=require('node:assert/strict');
let totalLeaves=0, checks=0, cases=0;
function bits(p,q,t,a){
 return ((t*t+(a+1)*t+q)%p)&1;
}
function check(p,m,id) {
 const D=2,K=p*p;
 const decode=t=>[t%p,Math.floor(t/p)];
 const enc=([x,y])=>x+p*y;
 const plus=(i,j)=>enc(decode(i).map((x,d)=>(x+decode(j)[d])%p));
 const options=Array.from({length:K},(_,i)=>i);
 function plan(key, depth, used) {
  let start=(id+depth+key*17)%(m*2);
  for(let j=0;j<m*2;j++){
    let q=(start+j)%(m*2);
    if(!(used>>q&1)) return q;
  }
  return null;
 }
 function trace(Z) {
  let key=1,used=0,path=[];
  for(let depth=0;depth<m*2;depth++){
    const q=plan(key,depth,used),party=Math.floor(q/2),field=q%2;
    assert.notEqual(q,null);
    const out=bits(p,q,decode(Z[party])[field],id+key);
    path.push({party,field,q,a:id+key,out});used|=1<<q;key=2*key+out;
  }
  return {key,path};
 }
 const actual=new Map, W=Array(m).fill(0);
 function enumerate(i) {
  if(i<m){for(let z=0;z<K;z++){W[i]=z;enumerate(i+1);}return;}
  const {key,path}=trace(W),sum=W.reduce(plus,0);
  if(!actual.has(key)) actual.set(key,{path,total:0,count:Array(K).fill(0)});
  let a=actual.get(key);a.total++;a.count[sum]++;
 }
 enumerate(0);
 const marginal=Array(K).fill(0);
 for(const a of actual.values()){
   const B=Array.from({length:m},(_,i)=>options.filter(z=>a.path.every(
     q=>q.party!==i||bits(p,q.q,decode(z)[q.field],q.a)===q.out)));
   assert.equal(B.reduce((q,S)=>q*S.length,1),a.total);
   let dist=Array(K).fill(0);dist[0]=1;
   for(const S of B){
     let out=Array(K).fill(0);
     for(let j=0;j<K;j++) for (const x of S)out[plus(j,x)]+=dist[j];
     dist=out;
   }
   for(let j=0;j<K;j++){
     assert.equal(dist[j],a.count[j]);
     // Condition on the exact sum vector; repeated-coordinate secrets are j=s+p*s.
     assert.equal(dist[j]*(p**D),a.count[j]*K);
     marginal[j]+=dist[j];checks++;
   }
   totalLeaves++;
 }
 assert.deepEqual(marginal,Array(K).fill(K**(m-1)));
 // Reserve law: fix all local trajectories except party i; sum 1/d_i by its leaf partition.
 for(let i=0;i<Math.min(2,m);i++){
   const b=Array(m).fill(0);
   for(let v=0;v<12;v++){
     for(let w=0;w<m;w++)b[w]=(v*17+w*11+id)%K;
     const groups=new Map();
     for(let z=0;z<K;z++){
       b[i]=z;const {key}=trace(b);groups.set(key,(groups.get(key)??0)+1);
     }
     assert.ok(groups.size<=4); // two possible bit replies by this party overall
     for(const [key,c] of groups){
       const densitySize=options.filter(z=>actual.get(key).path.every(q=>
         q.party!==i||bits(p,q.q,decode(z)[q.field],q.a)===q.out)).length;
       assert.equal(c,densitySize);
     }
   }
 }
 cases++;
}
for(const [p,m] of [[3,3],[3,4],[5,3],[5,4],[7,3]])for(let i=0;i<4;i++)check(p,m,i);
console.log(JSON.stringify({cases,totalLeaves,checks}));
