'use strict';
const mask=0xecc06fbad267fffdcf97d267fffdcf975b5acb7aaaa6baed1ffeb97b77b5fddd6ee7b2dc3de6fddd6ee64ce3dadad99a53df23ffedf79e3db7bebef6724fbdd352f8ef9fd64f4b1ecb7b55ede7f81ffefef87b6cb7357afad4576ee5d27ba7b67769e5f2ffd7be67b4f93ffe5ed79fee79f37a67e9ced39d4efe1efaeee6bec7n;
const assert=x=>{if(!x)throw Error('exact replay failed')};
const count=x=>x.toString(2).replace(/0/g,'').length;
const key=(a,b)=>Math.min(a,b)*256+Math.max(a,b), V=[...Array(256).keys()];
const n=x=>Array.from({length:8},(_,i)=>x^(1<<i));
const cross=(X,Y)=>{const s=new Set(Y);return X.reduce((a,x)=>a+n(x).filter(y=>s.has(y)).length,0);};
const ball=(x,y)=>{const s=new Set(n(x));for(const a of n(y))s.has(a)?s.delete(a):s.add(a);return [...s];};
const ls3={};for(const b of V.filter(x=>count(x)%2===1)){const d=count(b),e=cross(n(0),n(b));assert(e===(d===1?22:d===3?6:0));ls3[d]=e;}
let max812=0;
for(const b of V.filter(x=>count(x)%2===1))for(const c of V.filter(x=>count(x)%2===1&&x<b&&count(x^b)===2)){
 const W=ball(b,c);assert(W.length===12);max812=Math.max(max812,cross(n(0),W));
}
assert(max812===24);const cut84=8*16-2*cross(n(0),n(1));assert(cut84===84);
let bit=0;const A=new Set();
for(const x of V)for(let j=0;j<8;j++)if(!(x>>j&1)){if(mask>>BigInt(bit)&1n)A.add(key(x,x^(1<<j)));++bit;}
assert(bit===1024&&A.size===682);
const P=[0,1,9,8,10,42,40,44], Q=[];
for(const x of V)for(let j=0;j<8;j++)if(!(x>>j&1))for(let k=j+1;k<8;k++)if(!(x>>k&1)){
 const y=x^(1<<j),z=x^(1<<k),w=y^(1<<k);Q.push([[x,y,z,w],[key(x,y),key(x,z),key(y,w),key(z,w)]]);
}
assert(Q.length===1792&&Q.every(([,e])=>e.reduce((f,x)=>f+Number(A.has(x)),0)%2===1));
for(let j=1;j<P.length;j++)assert(A.delete(key(P[j-1],P[j])));
assert(A.size===675);
let E=0;const D=Array(256).fill(0);
for(const [v,e]of Q){const c=e.reduce((f,x)=>f+Number(A.has(x)),0);assert(c<4);if(c%2===0){E++;for(const x of v)D[x]++;}}
const O=[0,1].map(s=>V.filter(x=>count(x)%2===s&&D[x]%2===1));
const supports=[0,1].map(s=>V.filter(x=>count(x)%2===s&&D[x]>0).length);
assert(E===41&&JSON.stringify(supports)==='[25,23]'&&O[0].every(x=>n(44).includes(x))&&O[1].every(x=>n(0).includes(x))&&O.every(x=>x.length===8));
console.log(JSON.stringify({E,supports,O,ls3,max812,cut84,edgeIso24:V.slice(0,24).reduce((s,x)=>s+count(x),0)}));
