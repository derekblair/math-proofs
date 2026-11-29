
function direct(Q,L,C){
 const q=Q.length,N=L.reduce((s,x)=>s+x,0n),full=(1<<q)-1;
 const inc=Q.map((a,i)=>Q.reduce((m,b,j)=>{
   const x=a.every((v,k)=>v<b[k]),y=b.every((v,k)=>v<a[k]);
   return i!==j&&!x&&!y?m|1<<j:m;
 },0));
 let best=0n,slot=0;
 for(let a=1;a<=full;a++){
   let rest=a,w=0n;
   for(let i=0;i<q;i++)if(a>>i&1)w+=L[i];
   while(rest){
     const u=rest&-rest,j=31-Math.clz32(u);rest^=u;
     let R=rest&inc[j];
     w+=R?1n:C[j];
     while(R){const v=R&-R,k=31-Math.clz32(v);R^=v;if(rest&v){rest^=v;R|=rest&inc[k];}}
   }
   if(w>best){best=w;slot=a;}
 }
 return {best,witness:slot,j:N-(best>N?best-N:1n)};
}
function invert(p,L,C){
 const n=p.length, at=[];
 p.forEach((v,i)=>at[v]=i);
 const W=Array.from({length:n+1},()=>Array(n+1).fill(0n));
 const cand=Array.from({length:n+1},()=>Array(n+1).fill(undefined));
 let pushes=0,pops=0,updates=0;
 for(let r=0;r<n;r++){
   const E=Array(n+1).fill(0n),D=Array(n+1);
   for(let l=0;l<=r;l++)for(let c=0;c<n;c++){
     const stack=[]; let bonus=0n,z=0n,who=0;
     const base=W[l][c];
     for(let h=c;h<n;h++){
       const j=at[h];
       if(j>=l&&j<=r){
         who|=1<<j;z+=L[j];
         let right=j, score=C[j];
         while(stack.length&&stack.at(-1)[0]>j) {
           const [k,v]=stack.pop();if(k>right)right=k;
           bonus-=v;score=1n;pops++;
         }
         stack.push([right,score]);bonus+=score;pushes++;
       }
       if(who&&base+z+bonus>E[h+1]){
         const parent=[l,c];
         D[h+1]=[parent,who];E[h+1]=base+z+bonus;updates++;
       }
     }
   }
   for(let h=1;h<=n;h++){
     if(E[h]>W[r][h]&&E[h]>W[r+1][h-1]){
       W[r+1][h]=E[h];cand[r+1][h]=D[h];
     }else if(W[r][h]>=W[r+1][h-1]){
       W[r+1][h]=W[r][h];cand[r+1][h]=[[r,h],0];
     }else{
       W[r+1][h]=W[r+1][h-1];cand[r+1][h]=[[r+1,h-1],0];
     }
   }
 }
 let R=n,H=n,used=0;
 while(R&&H){const [prev,who]=cand[R][H];if(used&who)throw Error('bad DP overlap'); used|=who;[R,H]=prev;}
 return {best:W[n][n],used,pushes,pops,updates};
}
function verify(Q,L,C,used){
 const n=Q.length;
 const inc=(a,b)=>a!==b&&!Q[a].every((v,j)=>v<Q[b][j])&&!Q[b].every((v,j)=>v<Q[a][j]);
 const IDs=Q.map((_,i)=>i).filter(i=>used>>i&1);
 const remaining=new Set(IDs);
 let g=IDs.reduce((s,i)=>s+L[i],0n);
 while(remaining.size){
   const [z]=remaining, group=[z];remaining.delete(z);
   for(let i=0;i<group.length;i++)for(const t of remaining)if(inc(group[i],t)){
     remaining.delete(t);group.push(t);
   }
   g+=group.length===1?C[z]:1n;
 }
 return g;
}
function dRank(Q,L,C){
 const n=Q.length,d=Q[0].length,stride=[];
 for(let k=0;k<d;k++)stride.push((n+1)**k);
 function unpack(K){return stride.map(v=>Math.floor(K/v)%(n+1));}
 let loops=0;const all=(n+1)**d,D=Array(all).fill(0n);
 for(let hiK=0;hiK<all;hiK++){
   const hi=unpack(hiK);if(hi.includes(0))continue;
   let u=0n;
   for(const s of stride)if(D[hiK-s]>u)u=D[hiK-s];
   function pick(k,lo=[],key=0){
     if(k===d){
       loops++;
       const mask=Q.reduce((s,p,i)=>p.every((x,j)=>lo[j]<=x&&x<hi[j])?s|1<<i:s,0);
       if(mask){
         const z=verify(Q,L,C,mask)+D[key];if(z>u)u=z;
       }
       return;
     }
     for(let c=0;c<hi[k];c++)pick(k+1,[...lo,c],key+c*stride[k]);
   }
   pick(0);D[hiK]=u;
 }
 return {best:D[all-1],loops};
}

function dSweep(Q,L,C){
 const n=Q.length,d=Q[0].length, stride=[];
 for(let k=0;k<d-1;k++)stride.push((n+1)**k);
 const all=(n+1)**(d-1), D=Array.from({length:all},()=>Array(n+1).fill(0n));
 const at=[];Q.forEach((x,i)=>at[x[d-1]]=i);
 let updates=0;
 for(let key=0;key<all;key++){
   const hi=stride.map(s=>Math.floor(key/s)%(n+1));
   if(hi.includes(0))continue;
   const E=Array(n+1).fill(0n);
   function lower(k,lo=[],base=0){
     if(k<d-1){for(let a=0;a<hi[k];a++)lower(k+1,[...lo,a],base+stride[k]*a);return;}
     for(let lowY=0;lowY<n;lowY++){
       const stack=[];let wt=0n,bonus=0n;
       for(let h=lowY;h<n;h++){
         const id=at[h], p=Q[id].slice(0,d-1);
         if(p.every((a,k)=>lo[k]<=a&&a<hi[k])){
           wt+=L[id];let v=C[id],t=[...p];
           while(stack.length&&stack.at(-1).t.some((a,k)=>a>p[k])){
             const popped=stack.pop();bonus-=popped.v;
             t=t.map((a,k)=>Math.max(a,popped.t[k]));v=1n;
           }
           stack.push({t,v});bonus+=v;
         }
         const z=wt+bonus+D[base][lowY];if(wt&&z>E[h+1]){E[h+1]=z;updates++;}
       }
     }
   }
   lower(0);
   for(let h=1;h<=n;h++){
     let z=E[h]>D[key][h-1]?E[h]:D[key][h-1];
     for(const s of stride)if(D[key-s][h]>z)z=D[key-s][h];
     D[key][h]=z;
   }
 }
 return {best:D[all-1][n],updates};
}

let seed=67911;function rand(n){return Math.floor((seed=(Math.imul(seed,1664525)+1013904223)>>>0)*n/2**32);}
let c2=0,nstack=0,nops=0,nchoice=0,c3=0,b3=0,updates3=0;
function weights(q){const L=Array.from({length:q},()=>BigInt(1+rand(13))+BigInt(rand(5)?0:rand(10))**35n);return [L,L.map(n=>1n+BigInt(rand(19))%n)];}
function two(p){
 const Q=p.map((v,i)=>[i,v]),[L,C]=weights(p.length);
 const d=direct(Q,L,C),r=invert(p,L,C);
 if(d.best!==r.best||verify(Q,L,C,r.used)!==d.best)throw Error('stack DP mismatch');
 c2++;nstack+=r.pushes;nops+=r.pops;nchoice+=r.updates;
}
function P(n,p=[],s=0){if(p.length===n){two(p);return;}for(let i=0;i<n;i++)if(!(s>>i&1))P(n,[...p,i],s|1<<i);}
for(let n=1;n<=7;n++)P(n);
function permutation(n){const p=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){const j=rand(i+1);[p[i],p[j]]=[p[j],p[i]];}return p;}
for(let i=0;i<360;i++)two(permutation(8+i%4));
for(let i=0;i<245;i++){
 const n=2+i%5,a=permutation(n),b=permutation(n),Q=a.map((v,j)=>[j,v,b[j]]);
 const [L,C]=weights(n), x=direct(Q,L,C),y=dRank(Q,L,C),z=dSweep(Q,L,C);
 if(x.best!==y.best||x.best!==z.best)throw Error('3-rank DP mismatch');
 updates3+=z.updates;
 c3++;b3+=y.loops;
}
console.log({c2,nstack,nops,nchoice,c3,b3,updates3});
