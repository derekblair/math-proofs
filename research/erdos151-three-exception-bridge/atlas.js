'use strict';
const A=[[80,96,192,192,129,130,15,60],[112,96,192,192,129,131,15,60],[112,112,192,192,131,131,15,60],[48,144,96,192,67,133,28,42],[40,80,224,193,130,5,14,28],[168,112,224,65,130,7,14,21],[56,112,224,193,131,7,14,28]];
const count=x=>x.toString(2).replaceAll('0','').length;
function check(c,s){if(!c)throw Error(s);}
let observed=[];
for(const a of A){
 check(a.length===8,'wrong order');
 const d=a.map(count),l=d.flatMap((z,i)=>z===2?[i]:[]),h=d.flatMap((z,i)=>z===4?[i]:[]);
 check(d.every(x=>x>=2&&x<=4),'slot codegree');
 check(a.every((m,i)=>!(m>>i&1)&&a.every((n,j)=>(m>>j&1)===(n>>i&1))),'symmetric simple');
 check(l.length%2===0&&(h.length===0||h.length===2),'ordinary slot parity');
 const u=count(l.reduce((M,j)=>M|a[j],0));
 if(!h.length){
  check(l.length===0||l.length===2||l.length===4,'unsupported no-high low count');
  if(l.length)check(u>=4,'no-high lows can fit in three slots');
 }else{
  const [i,j]=h;const c=a[i]&a[j];check(!(a[i]>>j&1)&&count(c)===2&&l.filter(t=>c>>t&1).length===2,'precise bridges');
 }
 observed.push([h.length,l.length,u]);
}
console.log(JSON.stringify(observed));
