'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs');
const names=["empty","1:0","1:0,1:0","1:0,1:0,1:0","1:0,1:0,1:0,1:0","1:0,1:0,2:1","1:0,1:0,3:2","1:0,1:0,4:4","1:0,2:1","1:0,3:2","1:0,4:3","1:0,4:4","2:1","2:1,2:1","3:2","4:3","4:4","5:5"];
const sh=names.map(w=>w==='empty'?[0,0]:w.split(',').reduce(([a,b],p)=>{const [c,d]=p.split(':').map(Number);return[a+c,b+d];},[0,0]));
const K=[[0,1],[0,2],[1,2]],V=[[0,0],[0,1],[0,2],[1,1],[1,2],[2,2]],sig=new Set([3,4,5,6,10]);
function count(word){
 const S=[...word].map(Number),hi=S.filter(x=>x===3).length,lo=S.filter(x=>x===1).length;
 const T=K.filter((_,i)=>!S[i]),base=K.reduce((c,[i,j],x)=>{if(S[x]===3){c[i]++;c[j]++;}return c;},[0,0,0]);
 let n=0;const v=base.slice();
 function building(i,min,P,d){
  if(i!==T.length){
   const [x,y]=T[i];
   for(let j=min;j<sh.length;j++){
    const [k,e]=sh[j];v[x]+=k;v[y]+=k;
    if(v[x]<=10&&v[y]<=10)building(i+1,j,P+k,d+e);
    v[x]-=k;v[y]-=k;
   }
   return;
  }
  if(!d||process.env.DMIN&&d<+process.env.DMIN||process.env.DMAX&&d>+process.env.DMAX)return;
  function paths(budget,min,ord,R){
   if(P+ord+R>26)return;
   if(v.every(x=>sig.has(x))){
    function cycles(B,L,T){
     if(P+ord+R+T>26)return;
     if(ord+R+T)n+=Math.floor(B/3)+1;
     for(let s=L;s<=B;s++)cycles(B-s,s,T+s);
    }
    cycles(budget,4,0);
   }
   for(let k=min;k<budget*6;k++){
    const [x,y]=V[k%6],r=Math.floor(k/6);v[x]++;v[y]++;
    if(v[x]<=10&&v[y]<=10)paths(budget-1-r,k,ord+2,R+r);
    v[x]--;v[y]--;
   }
  }
  if(hi+d-lo>=1)paths(hi+d-lo,0,0,0);
 }
 building(0,0,0,0);
 return n;
}
const data=fs.readFileSync(0,'utf8'),states=new Map();
for(const l of data.split('\n')){
 const m=l.match(/statuses (\d{3}) packet mode ([01]) raw (\d+) .* unique (\d+) sha256 ([a-f0-9]{64})$/);
 if(m){const P=states.get(m[1])||{};assert.equal(P['p'+m[2]],undefined);P['p'+m[2]]=m.slice(3);states.set(m[1],P);}
 const q=l.match(/statuses (\d{3}) completion mode ([01]) (\{.*\})$/);
 if(q){const P=states.get(q[1]);assert(P);assert.equal(P['c'+q[2]],undefined);P['c'+q[2]]=JSON.parse(q[3]);}
}
const list=[];
for(const [w,P] of states){
 assert.deepEqual(P.p0,P.p1,w);assert.equal(+P.p0[0],count(w),w);
 for(const c of [P.c0,P.c1])assert(c&&c.whole===0&&c.cap===0,w);
 list.push([w,+P.p0[0]]);
}
assert(list.length);
for(const mode of [0,1])assert(data.includes('Fano flag positive signed typed-completion passes mode '+mode));
console.log('PASS independent arbitrary-count path/cycle census',JSON.stringify(list));
