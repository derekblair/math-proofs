'use strict';
const assert=(p,m)=>{if(!p)throw Error(m)},pc=x=>{let k=0;while(x){x&=x-1;k++}return k},choose=(n,k)=>{if(n<k||k<0)return 0;let x=1;for(let i=1;i<=k;i++)x=x*(n+1-i)/i;return x;};
function pop(gates,x,u,v){const c=x^u^v;let total=0;for(const [a,s] of gates){const g=y=>Number((y&a)===s);total+=Math.abs(g(x)-g(c^u)-g(c^v)+g(c));}return total;}
function full(n,t){let out=[];for(let A=1;A<1<<n;A++)if(pc(A)===t){let s=A;while(true){out.push([A,s]);if(!s)break;s=(s-1)&A;}}return out;}
function formula(n,t,u,v){return 4*(choose(n,t)-choose(n-pc(u),t)-choose(n-pc(v),t)+choose(n-pc(u|v),t));}
function singleBank(n,seed){let z=seed>>>0,out=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){z=(Math.imul(z,1664525)+1013904223)>>>0;let k=z>>>28,p=[a,b,c,d],A=p.reduce((s,x)=>s|1<<x,0),S=p.reduce((s,x,i)=>s|((k>>i&1)<<x),0);out.push([A,S]);}return out;}
function certify(n,seed,drops){
 const bank=singleBank(n,seed),M=new Map(bank),k=n-2;let min=Infinity,checks=0,worst=null,one=Infinity;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
  let rest=Array.from({length:n},(_,i)=>i).filter(i=>i!==a&&i!==b),E=[];
  for(let i=0;i<k;i++)for(let j=i+1;j<k;j++){let m=(1<<i)|(1<<j),A=(1<<a)|(1<<b)|(1<<rest[i])|(1<<rest[j]),s=M.get(A),v=((s>>rest[i]&1)<<i)|((s>>rest[j]&1)<<j);E.push([i,j,m,v]);}
  for(let x=0;x<1<<k;x++){let count=0,deg=new Uint8Array(k),adj=new Uint32Array(k);for(let [i,j,m,v] of E)if((x&m)===v){count++;deg[i]++;deg[j]++;adj[i]|=1<<j;}
   let removed=0;if(drops===1)removed=Math.max(...deg);else if(drops===2){for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)removed=Math.max(removed,deg[i]+deg[j]-(adj[i]>>j&1));}
   one=Math.min(one,count);const val=count-removed;if(val<min){min=val;worst={a,b,x};}checks++;
  }
 }
 return {n,seed,min,one,checks,worst,gates:bank.length,drops};
}
let exact=0,literalChecks=0;for(let n=2;n<=5;n++)for(let t=2;t<=n;t++){let gates=full(n,t);for(let u=0;u<1<<n;u++)for(let v=0;v<1<<n;v++)if(!(u&v))for(let x=0;x<1<<n;x++){assert(pop(gates,x,u,v)===formula(n,t,u,v),'exhaustive population');exact++;literalChecks+=gates.length;}}
let seed=0x351932f,rng=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;};let sampled=0;for(let n=6;n<=9;n++)for(let t=2;t<=Math.min(n,5);t++){let gates=full(n,t);for(let it=0;it<100;it++){let x=rng(1<<n),u=rng(1<<n),v=rng(1<<n)&~u;assert(pop(gates,x,u,v)===formula(n,t,u,v),'sample population');sampled++;literalChecks+=gates.length;}}
const c14=certify(14,9137,1);assert(c14.min===1&&c14.one===3&&c14.checks===372736,'finite one-sign bank');let literalBank=0;const g14=singleBank(14,9137);for(let it=0;it<2000;it++){let x=rng(1<<14),u=1<<rng(14),v=1<<rng(14);if(u&v)continue;if(it%2){let z=1<<rng(14);if(!(z&(u|v)))u|=z;}assert(pop(g14,x,u,v)>=pc(u)*pc(v),'one-sign literal residual');literalBank++;}
let budgets=0;for(let h=1;h<=15;h++)for(let a=0;a<=h;a++)for(let b=0;b<=h;b++){assert(h*(a+b)<=h*h+a*b,'balanced support budget');budgets++;}
console.log(JSON.stringify({exact,sampled,literalChecks,c14,literalBank,budgets}));
if(process.argv.includes('--n16'))console.log(JSON.stringify(certify(16,9137,2)));
