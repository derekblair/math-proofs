import assert from 'node:assert/strict';
// Exact sign of a+b√2, all inputs in a small, safe integer range.
function sign(a,b) {
  if(a===0)return Math.sign(b);
  if(b===0 || Math.sign(a)===Math.sign(b))return Math.sign(a);
  return Math.sign(a)*Math.sign(a*a-2*b*b);
}
const masks=Array.from({length:256},(_,m)=>m).filter(m=>m.toString(2).replaceAll('0','').length===4);
const pats=masks.map(m=>Array.from({length:8},(_,j)=>
 Array.from({length:8},(_,i)=>((m>>i)&1)*((m>>((i+j)&7))&1)).reduce((x,y)=>x+y,0)));
let reduction=0, sparseSlice=0;
for(const n of [12,16,20,24,28,32]){
for(let a=0;a<=n/2;a++)for(let b=0;b<=n;b++)for(let c=0;c<=n;c++)for(let d=b;d<=n;d++)for(let e=0;e<=n;e++){
 const x=[a,b,c,d,e,d,c,b];
 if(x.some((v,j)=>v&&x.some((w,k)=>w+x[(j+k)&7]>n)))continue;
 const u=2*(a+b+c+d), v=b-d; // L = (u+v√2)/n.
 const close=sign(100*u-178*n,100*v+50*n)<=0;
 const viaSharp=sign(25*u-28*n,25*v)<=0;
 if(!close&&!viaSharp)continue;
 const win=25*Math.min(4*a+6*b+4*c+2*d,4*a+8*c+4*e)<=64*n;
 if(close||2*d>n)assert(win);
 if(!win&&viaSharp){
   assert(sign(50*(d-b)-8*n,-8*n)>0); // d-b>4(1+√2)/25.
   if(a===0&&b===0){
     assert(4*c>n && 8*(2*d+c)>9*n);
     sparseSlice++;
   }
 }
 reduction++;
}
}
const N=256,K=32, add=(x,y)=>(((x>>5)+(y>>5))&7)*32+((x^y)&31);
const S=[];
for(const [j,k,p] of [[2,13,1],[3,16,0],[4,5,1],[5,16,0],[6,13,1]])for(let i=0;i<k;i++)S.push(j*K+2*i+p);
const t=new Set(S);
assert(!S.some(x=>S.some(y=>t.has(add(x,y)))));
assert(S.every(x=>(((x>>5)^x)&1)===1));
assert(sign(25*58-28*32,-25*16)<0);
assert(sign(5-2*13+5,16)>0);
const counts=masks.map((m,i)=>{
 const e2=Array.from({length:N},(_,g)=>g).reduce((z,g)=>
  z+(((m>>(g>>5))&1)?S.filter(s=>(m>>(add(g,s)>>5))&1).length:0),0);
 assert.equal(e2,K*S.reduce((z,s)=>z+pats[i][s>>5],0));
 return e2/2;
});
assert.equal(Math.min(...counts),1344);
assert(50*1344>N*N);
console.log(JSON.stringify({reduction,sparseSlice,wholeFiberMasks:masks.length,leastWholeFiberEdges:1344,
  actualLeastHalfEdges:0}));
