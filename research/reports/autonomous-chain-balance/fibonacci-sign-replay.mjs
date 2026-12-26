import assert from "node:assert/strict";
const B={p:[0n,1n,0n],a:0,b:1},C={p:[0n,0n,0n,1n,2n,15n],a:1,b:4};
function all(p,f){
 const n=p.length,full=(1n<<BigInt(n))-1n,w=Array(n),v=w.map((_,i)=>1n<<BigInt(i));
 const bits=Array.from({length:n},(_,i)=>1n<<BigInt(i));
 function walk(m,j){if(m===full){f(w);return;}for(let i=0;i<n;i++)if(!(bits[i]&m)&&!(p[i]&~m)){w[j]=i;walk(m|bits[i],j+1);}}walk(0n,0);
}
function join(blocks){
 let n=0,p=[],port=[];
 for(const b of blocks){
  const k=b.p.length,prior=(1n<<BigInt(n))-1n;
  for(let j=0;j<k;j++){
   let x=prior;if(j===b.a&&port.length)x^=1n<<BigInt(port.at(-1).b);
   p.push(x|(b.p[j]<<BigInt(n)));
  }
  port.push({a:n+b.a,b:n+b.b,offset:n});n+=k;
 }
 return {p,port};
}
function msg(m){let n=0n,d=1n;for(let j=0;j<m;j++)[n,d]=[n+2n*d,2n*n+3n*d];return [n,d];}
let counts=0,literal=0;
for(let m=0;m<=(process.argv.includes("--slow")?3:2);m++)for(let n=0;n<=2;n++){
 const bs=[...Array(m).fill(B),C,...Array(n).fill(B)],{p,port}=join(bs);
 const z=port[m].offset;let k=0n,j=0n;
 all(p,w=>{k++;if(w.indexOf(z+3)<w.indexOf(z+4))j++;});
 const [a,b]=msg(m),[c,d]=msg(n);
 const den=42n*b*d+15n*a*d+12n*b*c+3n*a*c;
 const num=27n*b*d+7n*a*d+12n*b*c+3n*a*c;
 assert(j*den===k*num);literal+=Number(k);counts++;
}
for(let m=0;m<128;m++){
 const [a,b]=msg(m);
 const z=3n*(a*a+a*b-b*b);
 assert((m%2===0&&z<0n)||(m%2===1&&z>0n));
 assert(39n*b*b+30n*a*b+6n*a*a>0n);
}
const robust=[];
for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){
 if(C.p[j]>>BigInt(i)&1n)continue;
 const checks=[];
 for(let x=0;x<=1;x++)for(let y=0;y<=1;y++){
  let den=0,num=0;all(C.p,w=>{let k=(w[0]===C.a?1+x:1)*(w.at(-1)===C.b?1+y:1);den+=k;if(w.indexOf(i)<w.indexOf(j))num+=k;});
  checks.push([num,den]);
 }
 if(checks.every(([a,b])=>3*a>=b&&3*a<=2*b))robust.push({pair:[i,j],checks});
}
assert(robust.length);
console.log(JSON.stringify({counts,literal,oscillations:128,robust}));
// Independent integer-square-root and sign operations in Z[sqrt(5)].
const add=(u,v)=>[u[0]+v[0],u[1]+v[1]];
const mul=(u,v)=>[u[0]*v[0]+5n*u[1]*v[1],u[0]*v[1]+u[1]*v[0]];
const minus=([a,b])=>[-a,-b];
const signZ=x=>x===0n?0:x>0n?1:-1;
function sg([a,b]){
 if(!b)return signZ(a);if(!a)return signZ(b);
 if(signZ(a)===signZ(b))return signZ(a);
 return a*a>5n*b*b?signZ(a):signZ(b);
}
const ab=q=>sg(q)<0?minus(q):q;
const q=[9n,-4n],pow=[[1n,0n]];
function Q(j){while(pow.length<=j)pow.push(mul(pow.at(-1),q));return pow[j];}
function viaMerging(rows){
 let data=rows.filter(([_,c])=>sg(c)).sort((a,b)=>a[0]-b[0]),counts=0,proof=[];
 while(data.length>=2){
  const [a,A]=data[0], [b,B]=data[1];
  const rest=data.slice(1).reduce((s,[_,c])=>add(s,ab(c)),[0n,0n]);
  let T=0;
  while(sg(add(ab(A),minus(mul(rest,Q(T)))))<=0)T++;
  if(b-a>=T)return [sg(A),counts,proof.concat(["lead",T])];
  let t=add(A,mul(B,Q(b-a)));counts++;
  proof.push(["merge",b-a,!sg(t)]);data=(!sg(t)?[]:[[a,t]]).concat(data.slice(2));
 }
 return [data.length?sg(data[0][1]):0,counts,proof];
}
let rng=0x1c3b5d17, cases=0,merges=0,zero=0,cancellations=0;
const rand=m=>((rng=(Math.imul(1664525,rng)+1013904223)>>>0)>>>8)%m;
for(let k=0;k<256;k++){
 const L=Array.from({length:2+rand(8)},()=>[rand(5),rand(5),rand(6),BigInt(rand(31)-15),BigInt(rand(31)-15)]);
 for(let z=0;z<32;z++){
  const m=rand(36), n=rand(36), rows=L.map(([a,b,c,d,e])=>[a*m+b*n+c,[d,e]]);
  if(z%11===0)rows.push([rows[0][0],minus(rows[0][1])]);
  const full=rows.reduce((a,[j,x])=>add(a,mul(x,Q(j))),[0n,0n]);
  const [out,c,proof]=viaMerging(rows);assert.equal(out,sg(full));merges+=c;cases++;zero+=out===0;cancellations+=proof.filter(x=>x[0]==="merge"&&x[2]).length;
 }
}
console.log(JSON.stringify({cases,merges,zero,cancellations}));

let exactSigns=0;
for(let m=0;m<=48;m++)for(let n=0;n<=48;n++){
 const [a,b]=msg(m),[c,d]=msg(n);
 const z=-3n*b*d-9n*a*d+12n*b*c+3n*a*c;
 const balance=m<n?m%2===1:n%2===0;
 assert.equal(z<0n,balance);assert(z!==0n);exactSigns++;
}
console.log(JSON.stringify({exactSigns}));
