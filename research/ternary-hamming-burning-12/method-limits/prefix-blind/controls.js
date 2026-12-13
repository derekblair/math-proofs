'use strict';
const assert=(p)=>{if(!p)throw Error('control')};
const n=4,N=3**n,digits=Array.from({length:N},(_,w)=>Array.from({length:n},(_,j)=>Math.floor(w/3**j)%3));
function pass(w,u,i){const a=[0,0,0]; for(let j=0;j<n;j++) a[(digits[w][j]-digits[u][j]+3)%3]++; return a.every(x=>Math.abs(3*x-n)<3*i);}
const words=[...Array(N).keys()].filter(w=>pass(w,0,1)), weights=words.map((_,i)=>i+1), denom=weights.reduce((s,x)=>s+x,0);
function fact(n){return n<=1?1:n*fact(n-1)}
function band(i){let t=0;for(let a=0;a<=n;a++)for(let b=0;b<=n-a;b++){const c=n-a-b;if([a,b,c].every(x=>Math.abs(3*x-n)<3*i))t+=fact(n)/(fact(a)*fact(b)*fact(c));}return t;}
const ranks=[2,3];let seq=0,one=0;
for(let u=0;u<N;u++)for(let w=0;w<words.length;w++)if(pass(words[w],u,2)){one+=weights[w];for(let v=0;v<N;v++)if(pass(words[w],v,3))seq+=weights[w];}
assert(one===denom*band(2));assert(seq===denom*band(2)*band(3));
let num=0, sum=0, ss=0;for(let w=0;w<3**6;w++){const x=Array.from({length:6},(_,i)=>Math.floor(w/3**i)%3);if([0,1,2].every(j=>x.filter(y=>y===j).length===2)){const m=x.filter((y,i)=>y===Math.floor(i/2)).length;num++;sum+=m;ss+=m*m;}}
assert(sum===2*num);assert((ss*num-sum*sum)*15===24*num*num);
console.log(JSON.stringify({words:words.length,denom,bandNumerators:ranks.map(band),one,seq,num,sum,ss}));
