'use strict';
const fs=require('node:fs');
const gPow=3,B=1<<gPow,N=1<<(3*gPow),mask=B-1;
function add(a,b){let n=0;for(let k=0;k<3;k++)n|=(((a>>(gPow*k))+(b>>(gPow*k)))&mask)<<(gPow*k);return n;}
const G=Array.from({length:N},(_,i)=>Uint16Array.from({length:N},(_,j)=>add(i,j))),bit=Array.from({length:N},(_,i)=>1n<<BigInt(i));
function enumSubgroups(){
 const seen=new Set([1n]),all=[1n];for(let i=0;i<all.length;i++){
 const H=all[i],A=[];for(let x=0;x<N;x++)if(H&bit[x])A.push(x);let cosets=H;
 for(let x=1;x<N;x++)if(!(cosets&bit[x])){
  let H2=H,v=x;for(const y of A)cosets|=bit[G[x][y]];
  for(let k=1;k<B&&!(H&bit[v]);k++,v=G[v][x])for(const y of A)H2|=bit[G[v][y]];
  if(!seen.has(H2)){seen.add(H2);all.push(H2);}
 }}return all;
}
function quotient(H,full=false){
 const R=[],s=Array(N).fill(-1),a=[];for(let x=0;x<N;x++)if(H&bit[x])a.push(x);
 for(let x=0;x<N;x++)if(s[x]<0){const k=R.length;R.push(x);for(const y of a)s[G[x][y]]=k;}
 if(!full&&(R.length<16||[1,8,64].every(x=>s[G[G[x][x]][G[x][x]]]===0)))return null;
 return {R,s};
}
const K=[[0,1,0],[0,2,0],[0,3,0],[1,2,1],[1,3,8],[2,3,64]];
function adjacency({R,s}){const A=Array.from({length:4*R.length},()=>[]);for(let i=0;i<R.length;i++)for(const [a,b,k] of K){const x=4*i+a,y=4*s[G[R[i]][k]]+b;A[x].push(y);A[y].push(x);}return A;}
if(require.main===module){const A=enumSubgroups();console.error('all',A.length);const out=[];for(const H of A){const Q=quotient(H);if(!Q)continue;out.push({H:String(H),order:Q.R.length,g:[Q.s[1],Q.s[8],Q.s[64]]});}console.log(JSON.stringify(out));console.error('relevant',out.length);}
module.exports={G,bit,quotient,adjacency,enumSubgroups};
