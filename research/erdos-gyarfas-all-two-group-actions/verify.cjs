'use strict';
const A=require('node:assert/strict');
// Codes 0,1,2,3 represent X,Y,X^-1,Y^-1.
const X=[0,2,1,0],Y=[0,3,1,0],paths=[X,Y,[...X].reverse(),[...Y].reverse()];
const U=[0,0,1,1,2,2],V=[0,0,0,1,1,2,2,2];
const inv=w=>[...w].reverse().map(x=>x^2);
const ang=w=>[w.filter(x=>x===0).length-w.filter(x=>x===2).length,w.filter(x=>x===1).length-w.filter(x=>x===3).length];
A.deepEqual(ang(U),[0,2]);A.deepEqual(ang(V),[0,2]);
const R=[0];for(const k of [...U,...V,...inv(U),...inv(V)])for(const v of paths[k].slice(1))
 if(R.length>=2&&R.at(-2)===v)R.pop();else R.push(v);
while(R.length>=4&&R[1]===R.at(-2)){R.shift();R.pop();}
A.equal(R.pop(),R[0]);A.equal(R.length,32);
const add=(p,i,a)=>{const c=(p.get(i)??0)+a;if(c)p.set(i,c);else p.delete(i);};
let a=0,b=0;const p=new Map(),states=[];
for(let i=0;i<R.length;i++){
 const u=R[i],v=R[(i+1)%R.length];states.push({u,a,b,p:new Map(p)});
 A([[0,1],[0,2],[0,3],[1,2],[1,3]].some(([x,y])=>x===Math.min(u,v)&&y===Math.max(u,v)));
 if(u===2&&v===1)a++;
 if(u===1&&v===2)a--;
 if(u===3&&v===1){add(p,a,1);b++;}
 if(u===1&&v===3){add(p,a,-1);b--;}
}
A.equal(a,0);A.equal(b,0);A.equal(p.size,0);
const polys=new Set();let max=0, opposite=0,same=0,diff=0;
for(let i=0;i<states.length;i++)for(let j=0;j<i;j++){
 const x=states[i],y=states[j];if(x.u!==y.u)continue;
 if(Math.abs(x.b-y.b)%2){opposite++;continue;}
 if(x.a!==y.a){diff++;max=Math.max(max,Math.abs(x.a-y.a));continue;}
 same++;
 const f=new Map(x.p);for(const [k,c] of y.p)add(f,k,-c);
 A(f.size);const idx=[...f.keys()],lo=Math.min(...idx),hi=Math.max(...idx),s=Math.sign(f.get(hi));
 const cs=Array.from({length:hi-lo+1},(_,j)=>s*(f.get(lo+j)??0)),c=cs.reduce((d,x)=>gcd(d,Math.abs(x)),0);
 A((c&(c-1))===0);const mono=cs.map(x=>x/c).join(',');
 A(['1','1,1','-1,1'].includes(mono));polys.add(cs.join(','));
}
function gcd(x,y){while(y){const t=x%y;x=y;y=t;}return x;}
A.equal(max,1);
A.deepEqual([...polys].sort(),['-2,2','2','2,2']);
console.log(JSON.stringify({cycle:R.length,oppositeParityPairs:opposite,differentAnglePairs:diff,equalPhasePairs:same,maxAngleDifference:max,polynomials:[...polys]}));
