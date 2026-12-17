'use strict';
console.log(JSON.stringify((() => {
let seed=0xe5ab0621;const random=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>9)%n;};
const tests=1200;let rec=0,eq=0,tail=0,prefix=0,thin=0,sharp=0;
for(let t=0;t<tests;t++){
 const n=5+random(9), p=Array(n).fill(0), chain=[0,1,2], c=2,a=0,C=1<<c;
 for(let i=3;i<n;i++){const h=random(3);p[i]|=(1<<chain[h]);chain[h]=i;if(t%7!==0)for(let j=0;j<i;j++)if(random(7)===0)p[i]|=1<<j;for(let j=0;j<i;j++)if(p[i]>>j&1)p[i]|=p[j];}
 const m=(1<<n)-1, D=new Map([[m,1n]]);
 function count(I){if(D.has(I))return D.get(I);let s=0n;for(let i=0;i<n;i++)if(!(I>>i&1)&&(I&p[i])===p[i])s+=count(I|(1<<i));D.set(I,s);return s;}
 const B=[];for(let i=1;i<n;i++)if(i!==c&&!(p[i]&((1<<a)|C)))B.push(i);
 if(B[0]!==1)throw Error('pure chain missing b');
 let I=0;const w=[count(C)];for(let i of B){if((p[i]&I)!==p[i])throw Error('invalid pure prefix');I|=1<<i;w.push(count(I|C));}
 // Independently count Q with c<a by delaying the selection of a until c is selected.
 const E=new Map([[m,1n]]);
 function target(I){if(E.has(I))return E.get(I);let s=0n;for(let i=0;i<n;i++)if(!(I>>i&1)&&(I&p[i])===p[i]&&(i!==a||(I&C)))s+=target(I|(1<<i));E.set(I,s);return s;}
 const sum=w.reduce((s,x)=>s+x,0n);if(sum!==target(0))throw Error('prefix sum');prefix++;
 const N=BigInt(n-1);
 for(let i=0;i+1<w.length;i++){const k=BigInt(i),l=(N-k)*w[0]*w[i+1],r=(N*w[1]-k*w[0])*w[i];if(l>r)throw Error('finite factor violation');if(l===r)eq++;rec++;}
 if(B.length===1){if(sum!==w[0]+w[1])throw Error('one-term tail');thin++;continue;}
 const den=w[0]-w[1];
 if(sum*den*(N-1n)>(N-1n)*w[0]*w[0]-w[1]*den)throw Error('closed bound');
 tail++;if(sum*den*(N-1n)===(N-1n)*w[0]*w[0]-w[1]*den)sharp++;
}
return {tests,prefix,rec,eq,tail,thin,sharp};
})()));
