'use strict';
const has=(m,k)=>Boolean(m&(1<<k));let checks=0,weakLeaves=0;
function row(n){
 const mod=x=>((x%n)+n)%n, R=i=>[mod(i-1),mod(i+1)], B=i=>{const h=i%2?2:4;return [mod(i-h),mod(i+h)];};
 const S=new Set(Array.from({length:Math.ceil(n/3)},(_,i)=>3*i).filter(i=>i<n-1));
 const P=[...Array.from({length:n-6},(_,i)=>i+6),0], known=new Set(P);
 const graph=Array.from({length:n},(_,i)=>new Set(R(i)));
 for(const i of [1,2,4,5]){
   const k=[...B(i)].find(k=>S.has(k)&&(!known.has(k)||k===0||k===6));
   if(k===undefined)throw Error('prefix domination');
   graph[i].add(k);graph[k].add(i);
 }
 let close=0,oddTerm=0;
 function visit(v,m){if(m.size===n){if(graph[v].size%2)oddTerm++;else throw Error('even terminal');
   if([...graph[v]].some(x=>known.has(x)&&x!==0&&x!==6))throw Error('interior pivot');
   if(graph[v].has(6))close++;return;}
  for(const w of graph[v])if(!m.has(w)){m.add(w);visit(w,m);m.delete(w);}
 }
 visit(0,new Set(P));if(close!==2||oddTerm<2)throw Error('anchored parity');
 let weak=null;
 if(n<=28){
  weak=0;
  function all(i,s){
   if(i===n){if(!s)return;weakLeaves++;
    for(let v=0;v<n;v++)if(R(v).some(x=>has(s,x))&&!B(v).some(x=>has(s,x)))return;
    weak++;return;
   }
   all(i+1,s);
   if((i===0||!has(s,i-1))&&(i!==n-1||!has(s,0)))all(i+1,s|(1<<i));
  }
  all(0,0);if(weak!==(n%3===0?3:0))throw Error('classification');
 }
 checks++;
 return {n,oddTerm,close,weak};
}
const a=[];for(let l=3;l<=65;l+=2)a.push(row(4*l));
console.log(JSON.stringify({checks,weakLeaves,small:a.filter(x=>x.weak!==null),anchoredCycles:a.reduce((s,x)=>s+x.close,0)}));