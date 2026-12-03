// Exact finite replay for a window where Gold strategy depends on the exterior.
const assert=require("node:assert/strict");
const orders=[[0,1,2],[0,2,1],[2,0,1]];
const queries=[[0,1],[0,2],[1,2]];
const cases=[];
for(const q of queries)for(const r of queries){
 const cells=Array.from({length:4},()=>[0n,0n,0n,0n]);
 for(const o of orders){
  const cell=[q,r].reduce((v,[a,b])=>2*v+Number(o.indexOf(a)<o.indexOf(b)),0);
  [1n,BigInt(o[0]===2),BigInt(o.at(-1)===2),0n].forEach((x,i)=>{cells[cell][i]+=x;});
 }
 cases.push(cells.map((row,j)=>row.map((q,i)=>cells.reduce((t,r)=>t+r[i],0n)-2n*q-cells[j^1][i])));
}
const sign=(forms,a,b,c,d)=>forms.every(([u,v,w,z])=>u*b*d+v*a*d+w*b*c+z*a*c>=0n);
assert(cases.every(q=>[0n,1n].some(s=>[0n,1n].some(t=>!sign(q,s,1n,t,1n)))));
assert.deepEqual(cases[5],[[1n,-1n,1n,0n],[2n,0n,1n,0n],[0n,1n,0n,0n],[0n,1n,-1n,0n]]);
assert.deepEqual(cases[7],[[0n,-1n,1n,0n],[0n,0n,1n,0n],[2n,1n,0n,0n],[1n,1n,-1n,0n]]);
let boundaries=0;
for(let i=1n;i<=11n;i++)for(let j=1n;j<=11n;j++)
for(let a=0n;a<=i;a++)for(let b=0n;b<=j;b++){
 assert(sign(cases[a*j>=b*i?5:7],a,i,b,j));
 boundaries++;
}

const add=([a,b],[c,d])=>[a+c,b+d];
const times=([a,b],[c,d])=>[a*c+13n*b*d,a*d+b*c];
const mul=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h];
const eye=[1n,0n,0n,1n], T=[3n,1n,1n,0n];
const jp=[[3n,1n],[2n,0n],[2n,0n],[-3n,1n]];
const jm=[[-3n,1n],[-2n,0n],[-2n,0n],[3n,1n]];
const P=[eye], S=[], a=[3n,1n], b=[3n,-1n];
let u=[1n,0n],v=[1n,0n];
for(let n=0;n<=48;n++){
 const row=jp.map((x,i)=>add(times(u,x),times(v,jm[i])));
 assert.deepEqual(row,P[n].map(x=>[0n,(2n<<BigInt(n))*x]));
 S.push(row);
 P.push(mul(P.at(-1),T));u=times(u,a);v=times(v,b);
}
console.log({boundaries,strategyCornerObstructions:cases.length,spectralIdentities:S.length});

// A specified strategy fails on the outer square but passes after one
// padding copy on each side, with unrelated quadratic period spectra.
const TL=[26n,8n,8n,2n],TR=[5n,1n,1n,0n];
let padded=0;
for(let d=1n;d<=13n;d++)for(let e=1n;e<=13n;e++)
for(let a=0n;a<=d;a++)for(let b=0n;b<=e;b++){
 const s=[8n*d+2n*a,26n*d+8n*a],t=[e,5n*e+b];
 assert(s[0]*t[1]>t[0]*s[1]);
 assert(sign(cases[5],...s,...t));padded++;
}
assert(!sign(cases[5],0n,1n,1n,1n));
console.log({padded});