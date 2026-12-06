'use strict';
const assert=require('node:assert/strict');
let seed=0x827318b1;
function rnd(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;}
function maps(pre,L,U){const n=pre.length,z=Array(n).fill(0),out=[];
 function rec(i){if(i===n){out.push(z.slice());return}let l=L[i];for(let j=0;j<i;j++)if(pre[i]>>j&1)l=Math.max(l,z[j]);
 for(let a=l;a<=U[i];a++){z[i]=a;rec(i+1);}}
 rec(0);return out;
}
const GE=(x,a)=>x.every((v,i)=>v>=a[i]);
const LE=(x,d)=>x.every((v,i)=>v<=d[i]);
let boxes=0,posPairs=0,negPairs=0,grids=0,thresholdPairs=0,totalMaps=0;
function swap(pre,x,y,k,positive){const n=pre.length,lo=x.map((a,i)=>Math.min(a,y[i])),hi=x.map((a,i)=>Math.max(a,y[i])),adj=Array.from({length:n},()=>[]);
 for(let j=0;j<n;j++)for(let i=0;i<j;i++)if((pre[j]>>i&1)&&hi[i]>lo[j]){adj[i].push(j);adj[j].push(i);assert.equal(x[i]<y[i],x[j]<y[j]);}
 const flag=Array(n).fill(false),Q=[];for(let i=0;i<n;i++)if(positive?lo[i]<k[i]:hi[i]>k[i]){flag[i]=true;Q.push(i);}
 for(let q=0;q<Q.length;q++)for(const i of adj[Q[q]])if(!flag[i]){flag[i]=true;Q.push(i);}
 return [x.map((a,i)=>flag[i]?y[i]:a),y.map((a,i)=>flag[i]?x[i]:a)];
}
function checkBox(pre,L,U,a,b,d){const G=maps(pre,L,U),A=G.filter(x=>GE(x,a)),B=G.filter(x=>GE(x,b)),AB=A.filter(x=>GE(x,b)),D=G.filter(x=>LE(x,d)),AD=A.filter(x=>LE(x,d)),S=new Set(G.map(JSON.stringify));
 assert(A.length*B.length<=AB.length*G.length);assert(AD.length*G.length<=A.length*D.length);
 const pos=new Set(),neg=new Set();
 for(const x of A)for(const y of B){const [p,q]=swap(pre,x,y,b,true);assert(S.has(JSON.stringify(p))&&S.has(JSON.stringify(q))&&GE(p,a)&&GE(p,b));assert.deepEqual(swap(pre,p,q,b,true),[x,y]);pos.add(JSON.stringify([p,q]));posPairs++;}
 for(const x of AD)for(const y of G){const [p,q]=swap(pre,x,y,d,false);assert(S.has(JSON.stringify(p))&&S.has(JSON.stringify(q))&&GE(p,a)&&LE(q,d));assert.deepEqual(swap(pre,p,q,d,false),[x,y]);neg.add(JSON.stringify([p,q]));negPairs++;}
 assert.equal(pos.size,A.length*B.length);assert.equal(neg.size,AD.length*G.length);boxes++;
}
function checkGrid(pre,q,v,u){const n=pre.length,R=Array.from({length:n},(_,i)=>i).filter(i=>i!==v&&i!==u),rpre=R.map(j=>R.reduce((a,i,k)=>a|((pre[j]>>i&1)<<k),0)),Dmaps=maps(rpre,R.map(()=>0),R.map(()=>q)),D=Dmaps.length;
 const f=Array.from({length:q+1},()=>Array(q+1).fill(0));
 let A=0,B=0,A0=0,B0=0,C=0;
 for(const z of Dmaps){
 let a=q,b=q;
 R.forEach((j,i)=>{if(pre[j]>>v&1)a=Math.min(a,z[i]);if(pre[j]>>u&1)b=Math.min(b,z[i]);});
 for(let x=0;x<=a;x++)for(let y=0;y<=b;y++)f[x][y]++;
 }
 for(let s=0;s<=q;s++)for(let t=0;t<=q;t++){
 const g=s+t<=q?f[s][s+t]:0,h=s+t<=q?f[s+t][s]:0;
 assert(D*g<=f[s][s]*f[0][t]);assert(D*h<=f[s][s]*f[t][0]);A+=g;B+=h;thresholdPairs+=2;
 }
 for(let i=0;i<=q;i++){A0+=f[0][i];B0+=f[i][0];C+=f[i][i];}
 const full=maps(pre,pre.map(()=>0),pre.map(()=>q));assert.equal(A,full.filter(z=>z[v]<=z[u]).length);assert.equal(B,full.filter(z=>z[u]<=z[v]).length);
 assert(A*D<=A0*C&&2*A*D>=A0*C);assert(B*D<=B0*C&&2*B*D>=B0*C);
 assert(2*A*B0>=B*A0&&2*B*A0>=A*B0);grids++;totalMaps+=full.length;
}
for(let n=1;n<=5;n++)for(let r=0;r<50;r++){
 const pre=Array(n).fill(0);for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(rnd()%100<50)pre[j]|=1<<i;
 const U=pre.map(()=>2+rnd()%3),L=U.map(x=>rnd()%(x+1)),a=U.map(x=>rnd()%(x+1)),b=U.map(x=>rnd()%(x+1)),d=U.map(x=>rnd()%(x+1));checkBox(pre,L,U,a,b,d);
 // Wide boxes keep nontrivial fibers.
 checkBox(pre,pre.map(()=>0),pre.map(()=>2),pre.map(()=>rnd()%2),pre.map(()=>rnd()%2),pre.map(()=>1+rnd()%2));
}
for(let n=2;n<=7;n++)for(let r=0;r<50;r++){
 const pre=Array(n).fill(0);for(let j=2;j<n;j++)for(let i=0;i<j;i++)if(rnd()%100<50)pre[j]|=(1<<i)|pre[i];
 checkGrid(pre,2+rnd()%4,0,1);
}
console.log(JSON.stringify({boxes,posPairs,negPairs,grids,thresholdPairs,totalMaps},null,2));