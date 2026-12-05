/* Exact rational replay of learned row-wise categorical confidence and batched repair. */
const hw=x=>{let n=0;while(x){x&=x-1;n++}return n;};
function add([a,b],[c,d]){return [a*d+b*c,b*d]}
const less=([a,b],[c,d])=>a*d<c*b;
const stat={fixtures:0,labels:0,patterns:0,prefixQueries:0,enumeratedRight:0,repairLeaves:0,rowFallback:0,predictedWithNoLoss:0};
function test(a,b,t,q,R){
 const A=1<<a,B=1<<b, X=Array.from({length:A},(_,x)=>x).filter(x=>0<=t-hw(x)&&t-hw(x)<=b);
 const masks=Array.from({length:B},(_,x)=>x).filter(J=>hw(J)<=q),P=Array(A);
 let ans=0,want=0,previous=0,repairPotential=[0n,1n];
 function triples(l,p,J,x){
  const M=new Map();for(let y=p;y<B;y+=1<<l)if(hw(y)+hw(x)===t){
   const k=y&J,z=M.get(k)??[0n,0n,0n],r=R(x,y);
   M.set(k,[z[0]+1n,z[1]+r,z[2]+r*r]);
  }return M;
 }
 for(const x of X){
  const list=Array.from({length:B},(_,i)=>i).filter(y=>hw(x)+hw(y)===t);
  want+=list.filter(y=>R(x,y)>=0n).length;stat.labels+=list.length;
  let best;
  for(const J of masks){
   const cells=triples(0,0,J,x);let loss=[0n,1n],base=0;
   for(const [n,a,b]of cells.values()){if(b)loss=add(loss,[n*b-a*a,b]);
    if(a>=0n)base+=Number(n);stat.patterns++;}
   if(!best||less(loss,best.loss))best={J,cells,loss,base};
  }
  P[x]=best;
  if(!less(best.loss,[BigInt(list.length),1n])){ans+=list.filter(y=>R(x,y)>=0n).length;stat.rowFallback++;continue;}
  ans+=best.base;previous+=best.base;
  repairPotential=add(repairPotential,best.loss);
  if(best.loss[0]===0n)stat.predictedWithNoLoss++;
 }
 const visits=Array(b+1).fill(0),records=Array(b+1).fill(0);
 function visit(p,l,S){
  visits[l]+=S.length;records[l]+=1<<(b-l);const rows=[];
  for(const x of S){
   const Z=P[x],F=triples(l,p,Z.J,x);let E=[0n,1n],brute=[0n,1n];
   for(const [v,[n,a,b]]of F){
    const [_,c,d]=Z.cells.get(v);
    if(!d)continue;
    E=add(E,[n*d*d-2n*c*d*a+c*c*b,d*d]);
   }
   for(let y=p;y<B;y+=1<<l)if(hw(y)+hw(x)===t){
    const [_,c,d]=Z.cells.get(y&Z.J);if(d){const z=c*R(x,y)-d;brute=add(brute,[z*z,d*d]);}
   }
   if(brute[0]*E[1]!==E[0]*brute[1])throw Error("moment energy");
   if(!less(E,[1n,1n])){
    if(l===b){const before=Z.cells.get(p&Z.J)[1]>=0n,after=R(x,p)>=0n;ans+=(+after)-(+before);stat.repairLeaves++;}
    else rows.push(x);
   }
  }
  if(rows.length){visit(p,l+1,rows);visit(p|(1<<l),l+1,rows);}
 }
 const live=X.filter(x=>{let Y=0;for(let y=0;y<B;y++)Y+=+(hw(y)+hw(x)===t);return less(P[x].loss,[BigInt(Y),1n]);});
 if(live.length)visit(0,0,live);
 if(ans!==want||records.some(n=>n>B)||visits.some((n,l)=>l&&BigInt(n)*repairPotential[1]>2n*repairPotential[0]))throw Error("exactness or amortization");
 stat.prefixQueries+=visits.reduce((s,n)=>s+n,0);stat.enumeratedRight+=records.reduce((s,n)=>s+n,0);stat.fixtures++;
}
let sd=19512;const rnd=n=>((sd=(Math.imul(sd,1664525)+1013904223)>>>0)>>>8)%n;
for(let a=2;a<=5;a++)for(let b=2;b<=5;b++)for(let f=0;f<7;f++){
 const U=Array.from({length:1<<a},()=>rnd(b)),v=Array.from({length:1<<a},()=>BigInt(rnd(21)-10));
 const noise=Array.from({length:(1<<a)*(1<<b)},()=>BigInt(rnd(51)-25));
 const R=(x,y)=> f===0?0n:f===1?noise[x*(1<<b)+y]:((y>>U[x]&1)?-1n:1n)*v[x]* (1n<<BigInt(a+b))+(f===2?0n:noise[x*(1<<b)+y]);
 test(a,b,(a+b)>>1,Math.min(f%3,b),R);
}
for(let a=2;a<=5;a++){
 const R=(x,y)=>((y>>((x+1)%a)&1)?1n:-1n)*(1n<<BigInt(3*a))+BigInt(y+1);
 test(a,a,a,1,R);
}
console.log(JSON.stringify(stat));