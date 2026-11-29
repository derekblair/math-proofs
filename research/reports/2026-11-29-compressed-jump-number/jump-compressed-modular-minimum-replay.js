"use strict";
function close(P){P=P.slice();for(let i=0;i<P.length;i++)for(let j=0;j<P.length;j++)if(P[j]>>i&1)P[j]|=P[i];return P;}
function expand(Q,C){
 let A=[],off=C.map((x,i)=>C.slice(0,i).reduce((z,a)=>z+a.length,0));
 for(let i=0;i<C.length;i++)for(let x of C[i]){
  let b=x<<off[i];for(let j=0;j<i;j++)if(Q[i]>>j&1)b|=((1<<C[j].length)-1)<<off[j];
  A.push(b);
 }
 return A;
}
function opt(P){
 const n=P.length,U=(1<<n)-1, D=Array(U+1),parent=Array(U+1);
 D[0]=new Int8Array(n).fill(-100);
 for(let S=0;S<U;S++)if(D[S])for(let v=0;v<n;v++)if(!(S>>v&1)&&(S&P[v])===P[v]){
  let X=S|1<<v;
  if(!D[X]){D[X]=new Int8Array(n).fill(-100);parent[X]=new Int8Array(n).fill(-1);}
  if(!S)D[X][v]=0;
  else for(let u=0;u<n;u++)if(S>>u&1){
   const z=D[S][u]+(P[v]>>u&1);if(z>D[X][v]){D[X][v]=z;parent[X][v]=u;}
  }
 }
 const best=Math.max(...D[U]);let v=D[U].indexOf(best), S=U, L=[];
 while(S){L.push(v);let w=parent[S][v];S^=1<<v;v=w;}
 L.reverse();
 const parts=[];let w=-1;for(let v of L){
   if(w<0||!(P[v]>>w&1))parts.push([]);
   parts.at(-1).push(v);w=v;
 }
 return parts;
}
function twoport(Q,C,V){
 const q=Q.length,W=expand(Q,C.map(()=>[0,1])),U=(1<<W.length)-1;
 const internal=(a,b)=>a===b-1&&a%2===0;
 const allow=(a,b)=>a>=0&&(W[b]>>a&1)&&(!internal(a,b)||V[a>>1].length===1);
 const r=C.reduce((z,P,i)=>P.length===1?z|1<<i:z,0);
 let best=-1,L=null,seq=[];
 function visit(S,last,score,seen){
  if(S===U){if((seen&r)===r&&score>best){best=score;L=seq.slice();}return;}
  for(let j=0;j<W.length;j++)if(!(S>>j&1)&&(S&W[j])===W[j]){
   let b=+Boolean(allow(last,j));seq.push(j);
   visit(S|1<<j,j,score+b,seen|(b&&internal(last,j)?1<<(j>>1):0));seq.pop();
  }
 }
 visit(0,-1,0,0);
 if(!L)throw Error('no skeleton');
 let I=0;
 for(let j=1;j<L.length;j++)if(internal(L[j-1],L[j])&&allow(L[j-1],L[j]))I|=1<<(L[j]>>1);
 const seg=[];
 for(let j=0;j<L.length;j++){
   let v=L[j],b=j>0&&allow(L[j-1],v),i=v>>1;
   if(!b)seg.push([]);
   if(I>>i&1){if(!(v&1))seg.at(-1).push(...V[i][0].map(w=>[i,w]));}
   else{
      let B=V[i].length>1?V[i]:[V[i][0].slice(0,1),V[i][0].slice(1)];
      let e=v&1?B.at(-1):B[0];
      seg.at(-1).push(...e.map(w=>[i,w]));
      if(!(v&1)&&B.length>2){
        if(j+1<L.length&&allow(v,L[j+1]))throw Error('nonterminal first');
        for(const z of B.slice(1,-1))seg.push(z.map(w=>[i,w]));
      }
   }
 }
 const formula=V.reduce((z,B)=>z+Math.max(2,B.length),0)-best;
 return {formula,blocks:seg,best};
}
let seed=73549;function rng(m){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>7)%m;}
function random(n){let P=Array(n).fill(0);for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)if(!rng(3))P[v]|=1<<u;return close(P);}
let tests=0,childrenNonchain=0, improvedOverAdditive=0;
for(let t=0;t<341;t++){
 const q=t===340?6:1+rng(4),Q=t===340?[0,0,0,5,7,15]:random(q),
     C=t===340?[[0,0,0],[0],[0,0],[0,0],[0,0],[0]]:Array.from({length:q},()=>random(1+rng(4)));
 const P=expand(Q,C),V=C.map(opt), expected=opt(P).length, R=twoport(Q,C,V);
 const anti=C.map((a,i)=>V[i].length===1?[0]:[0,0]),small=opt(expand(Q,anti)).length+V.reduce((z,B)=>z+Math.max(0,B.length-2),0);
 const off=C.map((x,i)=>C.slice(0,i).reduce((z,a)=>z+a.length,0)), L=R.blocks.flat().map(([i,v])=>off[i]+v);
 if(R.formula!==expected||R.blocks.length!==expected||small!==expected||L.length!==P.length)
   throw Error(JSON.stringify({Q,C,R,expected,small}));
 let S=0,k=0,last=-1;
 for(const v of L){if((S>>v&1)||(S&P[v])!==P[v])throw Error("not extension");
  if(last<0||!(P[v]>>last&1))k++;S|=1<<v;last=v;
 }
 if(k!==expected)throw Error("output not optimum");
 const additive=opt(Q).length+V.reduce((a,b)=>a+b.length-1,0);
 if(expected<additive)improvedOverAdditive++;
 if(t===340&&!(expected===8&&additive===9))throw Error(JSON.stringify({expected,additive}));
 tests++;childrenNonchain+=V.filter(B=>B.length>1).length;
}
console.log(JSON.stringify({tests,childrenNonchain,improvedOverAdditive}));

// Symbolic width-zero repeated-child control; no expanded vertices or blocks.
let dag=[{blocks:1n, first:'leaf', middle:[], last:'leaf'}];
for(let z=1;z<=120;z++){
 const child=dag.at(-1), c=child.blocks;
 const base=(c===1n)?2n:4n, offset=(c===1n)?0n:2n*(c-2n);
 dag.push({blocks:base+offset, first:[0,z-1,'first'],
  middle:c===1n?[]:[[0,z-1,'middle'],[0,z-1,'last'],[1,z-1,'first'],[1,z-1,'middle']],
  last:[1,z-1,'last']});
}
if(dag.length!==121 || dag.at(-1).blocks!==(1n<<120n))throw Error('symbolic width-zero DAG');
console.log(JSON.stringify({symbolicDagNodes:dag.length,optimalBlocks:String(dag.at(-1).blocks)}));
