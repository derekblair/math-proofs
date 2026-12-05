'use strict';
function countTriangle(tris,cap=Infinity){
 const n=tris.length*3,blue=new Int16Array(n).fill(-1),red=new Int16Array(n).fill(-1),covered=new Uint8Array(n);let visits=0,feasible=0,alternates=0,single=0,maxAlt=0,minBlue=n,byK={},firstMulti=null,firstSingle=null;
 function rec(k,sz){
  if(visits>=cap)return;
  if(k===tris.length){
   visits++;if(!sz)return;
   let z=0;while(blue[z]>=0)z++;if(z===n)throw Error("tri all");let run=0,p=-1;
   for(let off=1;off<n;off++){let i=(z+off)%n;if(blue[i]>=0){if(run%2){red[i]=p;red[p]=i;}else p=i;run++;}else{if(run%2){for(let off2=1;off2<n;off2++)red[(z+off2)%n]=-1;return;}run=0;}}
   if(run%2){red.fill(-1);return;}
   feasible++;
   let at=0,prev=-1,len=0;while(true){
    let neigh=[(at+1)%n,(at+n-1)%n,blue[at]].filter(x=>x>=0&&x!==red[at]&&x!==prev);let nx=neigh[0];if(nx===undefined)throw Error("deg");prev=at;at=nx;len++;if(at===0||len>n)break;
   }
   if(len===n){alternates++;minBlue=Math.min(minBlue,sz);let seen=new Uint8Array(n),cc=0;
    for(let i=0;i<n;i++)if(blue[i]>=0&&!seen[i]){cc++;let a=i;do{seen[a]=1;let b=blue[a];seen[b]=1;a=red[b];}while(a!==i);}
    byK[cc]=(byK[cc]||0)+1;let e=Array.from({length:n},(_,i)=>red[i]===(i+1)%n);for(let i=0;i<n;i++)if(!e[i])covered[i]=1;
    let v={U:Array.from(blue),T:Array.from(red),sz,cc};if(cc===1){single++;if(!firstSingle)firstSingle=v;}else if(!firstMulti)firstMulti=v;
   }
   red.fill(-1);return;
  }
  rec(k+1,sz);let T=tris[k];for(let a=0;a<3;a++)for(let b=a+1;b<3;b++){blue[T[a]]=T[b];blue[T[b]]=T[a];rec(k+1,sz+1);blue[T[a]]=blue[T[b]]=-1;}
 }
 rec(0,0);return {n,visits,feasible,alternates,single,byK,minBlue,uncovered:covered.reduce((a,b)=>a+Number(!b),0),firstMulti,firstSingle,capHit:visits>=cap};
}
function fullPath(tris){const n=3*tris.length,blue=new Int16Array(n).fill(-1),red=new Int16Array(n).fill(-1);let count=0,feas=0,first=null;
 function go(t){if(t===tris.length){let run=0,p=-1;red.fill(-1);for(let i=0;i<n;i++){if(blue[i]>=0){if(run%2){red[i]=p;red[p]=i;}else p=i;run++;}else{if(run%2)return;run=0;}}if(run%2)return;feas++;
 let v=0,prev=-1,len=1;while(v!==n-1){let nx=[v-1,v+1,blue[v]].find(x=>x>=0&&x<n&&x!==prev&&x!==red[v]);if(nx===undefined||++len>n)return;prev=v;v=nx;}if(len===n){count++;if(!first)first={blue:Array.from(blue),red:Array.from(red)};}return;}
 let T=tris[t];for(let i=0;i<3;i++){let a=T[i],b=T[(i+1)%3];blue[a]=b;blue[b]=a;go(t+1);blue[a]=blue[b]=-1;}
 }go(0);return{count,feas,first};}
let seed=0x4856ad;const rng=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;};
function randomTriangle(n){while(true){let p=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=rng(i+1);[p[i],p[j]]=[p[j],p[i]];}let T=Array.from({length:n/3},(_,i)=>p.slice(3*i,3*i+3));if(T.every(t=>t.every((a,i)=>t.every((b,j)=>i===j||Math.abs(a-b)!==1&&Math.abs(a-b)!==n-1))))return T;}}
if(process.argv.includes('--random'))for(let n of [6,9,12,15,18,21,24]){let min=Infinity,zero=0,multi=0;for(let i=0;i<150;i++){let r=countTriangle(randomTriangle(n));if(!r.single)zero++;if(r.firstMulti)multi++;min=Math.min(min,r.single);}console.log(JSON.stringify({n,min,zero,multi}));}
if(process.argv.includes('--path'))for(let n of [6,9,12,15]){let used=new Uint8Array(n),t=[],total=0,min=Infinity,zero=null;
 function partitions(){if(zero)return;let a=used.indexOf(0);if(a<0){total++;let r=fullPath(t);min=Math.min(min,r.count);if(!r.count){zero={t:t.map(x=>x.slice()),r};return;}return;}used[a]=1;for(let b=a+2;b<n;b++)if(!used[b]){used[b]=1;for(let c=b+2;c<n;c++)if(!used[c]){used[c]=1;t.push([a,b,c]);partitions();t.pop();used[c]=0;if(zero)break;}used[b]=0;if(zero)break;}used[a]=0;}
 partitions();console.log(JSON.stringify({n,total,min,zero}));if(zero)break;}