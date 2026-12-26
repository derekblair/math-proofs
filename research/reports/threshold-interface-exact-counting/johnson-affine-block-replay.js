
const ok=(s,m)=>{if(!s)throw Error(m)},bt=(x,k)=>(x>>>k)&1;
function wt(x){let u=0;for(;x;x&=x-1)u++;return u;}
function parity(x){return wt(x)&1;}
const planes=new Set();for(let v=0;v<256;v++)if(wt(v)===4){let a=0;for(let u=0;u<8;u++)if(bt(v,u))a^=u;if(a===0)planes.add(v);}
ok(planes.size===14,"four-planes");
const G=[];for(let a=0;a<8;a++)for(let b=0;b<8;b++)for(let c=0;c<8;c++){
  let f=Array.from({length:8},(_,i)=>parity(i&a)+2*parity(i&b)+4*parity(i&c));if(new Set(f).size!==8)continue;
  for(let h=0;h<8;h++)G.push(f.map(v=>v^h));}
ok(G.length===1344,"AGL group order");
const O=[],loc=[];for(let v=0;v<256;v++)if(loc[v]===undefined){
  let U=[...new Set(G.map(g=>g.reduce((s,p,i)=>s|(bt(v,i)<<p),0)))];
  ok(U.every(z=>wt(z)===wt(v)&&planes.has(z)===planes.has(v)),"AGL invariant");
  for(let z of U)loc[z]=O.length;O.push(U);}
ok(O.length===10,"ten orbits");
const sw=(x,i,j)=>bt(x,i)===bt(x,j)?x:x^(1<<i)^(1<<j),d=x=>wt(x)+9*Number(planes.has(x));
let pairChecks=0,points=0,mins=[],profileSizes=[];
for(let m=1;m<=2;m++){
  const n=8*m,A=Array.from({length:1<<n},(_,i)=>i).filter(x=>wt(x)===n/2);
  const D=x=>d(x&255)+(m===2?32*d(x>>>8):0),P=new Set(A.map(x=>loc[x&255]+10*(m===2?loc[x>>>8]:0)));profileSizes.push(P.size);
  let lo=A.length;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let E=0;for(let x of A){let y=sw(x,i,j);E+=Number(D(x)!==D(y));points++;}
    ok(E>0,"no exchangeable pair");lo=Math.min(lo,E);pairChecks++;}
  mins.push([lo,A.length]);
}
console.log({planeCount:planes.size,group:G.length,orbits:O.length,pairChecks,points,mins,profileSizes});