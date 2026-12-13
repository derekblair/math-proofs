'use strict';
const E=41, MAX=2*E,T=39;
const pc=x=>x.toString(2).replace(/0/g,'').length;
const V=[...Array(128).keys()].sort((a,b)=>pc(a)-pc(b)||(a===b?0:((a&(a^b)&-(a^b))?-1:1)));
const H=[0],S=new Set();for(const x of V){S.add(x);for(let j=0;j<7;j++)S.add(x^(1<<j));H.push(S.size)}
const f=t=>H.findLastIndex(x=>x<=t), g=[0];for(let i=0;i<256;i++)g.push(g.at(-1)+pc(i));
const types=[[1,2,2,0]];
for(let e=2;e<=E;e++){
 const v=e+1;
 if(e<=28)types.push([e,v,1,Math.min(2*[0,0,1,3,6,10,15,21,20,21,25,30,36,34,39,45,48,44,41,39,36,36,31,27,24,18,12,6,0][e],8*(v-2))]); // Star (inc P3)
 if(e>=3)types.push([e,v,e===3?4:2,8*(v-4)]); // Other trees (P4 invertible)
 if(e===3)types.push([3,3,3,0]); // Triangle invertible whenever signs nonzero
 for(let v=4;v<=e;v++)if(e<=v*(v-1)/2){
 if(e===4&&v===4) types.push([e,v,0,4]); 
 else if(e===v){if(e%2)types.push([e,v,v,0]);else types.push([e,v,0,16]);types.push([e,v,1,8*(v-4)]);}
 else types.push([e,v,0,8*(v-2)]);
} // Remaining connected nontrees
}
const D=Array.from({length:E+1},()=>Array.from({length:MAX+1},()=>new Int16Array(T+1).fill(-1)));D[0][0][0]=0;
for(let e=0;e<E;e++)for(let v=0;v<=2*e;v++)for(let k=0;k<=T;k++)if(D[e][v][k]>=0){
 for(const [a,b,c,h] of types)if(e+a<=E&&k+c<=T){D[e+a][v+b][k+c]=Math.max(D[e+a][v+b][k+c],D[e][v][k]+h);}
}
function cap(s,k){return Math.max(...D[E][s].slice(0,k+1));}
let N=[], max=0;
for(let s=1;s<=MAX;s++)for(let t=1;t<=MAX;t++){const p=cap(s,f(t)),q=cap(t,f(s));if(p<0||q<0)continue;if(Math.max(8*s-p,8*t-q)>g[s+t])continue;N.push([s,t,p,q]);max=Math.max(max,s,t);}

const assert=x=>{if(!x)throw Error("replay")};
function square(n){if(n<0n)return false;if(n===0n)return true;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){let y=(x+n/x)/2n;if(y>=x)return x*x===n;x=y;}}
const minima=[5,4,3,4,3,2,1], cnt=Array(7).fill(0), allstar=[];
function gen(r,e,d,c,b){
 if(r===8){if(e!==41)return;const s=41+c;if(s>57||c+cnt[0]>f(s)||8*s-b>g[2*s]||!square(d))return;allstar.push([...cnt]);return;}
 for(let m=0;e+r*m<=41;m++)if(!m||m>=minima[r-1]){cnt[r-1]=m;gen(r+1,e+r*m,d*BigInt(16-r)**BigInt(m),c+m,b+r*(r-1)*m);}
}
gen(1,0,1n,0,0);
assert(allstar.length===7&&allstar.every(a=>a[6]>=1));
const d=57,o=53,maxf=f(o),minb=8*d-g[d+o],skew=[],seq=[];
function rec(j,e,v,k,h){
 if(e===E){if(v===d&&h>=minb)skew.push(seq.map(x=>types[x]));return;}
 if(v>d||v+2*(E-e)<d||k>maxf)return;
 const cc=Math.max(...D[E-e][d-v].slice(0,maxf-k+1));if(cc<0||h+cc<minb)return;
 for(let i=j;i<types.length;i++){const [a,b,c,w]=types[i];if(e+a>E||v+b>d||k+c>maxf)continue;seq.push(i);rec(i,e+a,v+b,k+c,h+w);seq.pop();}
}
rec(0,0,0,0,0);
const out=skew.map(K=>{assert(K.every(([e,v,k])=>v===e+1&&k===(e===1?2:1)));const c={};let z=1n;for(const [r] of K){c[r]=(c[r]??0)+1;z*=BigInt(16-r);}assert(!square(z));let sf=1n;for(let p=2n;p<=z;p++){let k=0;while(z%p===0n){z/=p;k++;}if(k%2)sf*=p;}return {c,sf:Number(sf)};});
assert(JSON.stringify(out.map(x=>x.sf))==='[15,210,78,10]');
console.log(JSON.stringify({allstar,skew:out,maxf,minb}));
