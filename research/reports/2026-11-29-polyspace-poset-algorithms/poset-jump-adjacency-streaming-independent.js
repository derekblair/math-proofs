"use strict";
function replay(){
let seed=0xc017f4af, tests=0,queries=0,skipped=0,emptyQueries=0,conditional=0;
function rng(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;}
const ck=(a,m)=>{if(!a)throw Error(m);};
const same=(A,B)=>A.length===B.length&&A.every((x,i)=>x.length===B[i].length&&x.every((v,j)=>v===B[i][j]));
const mat=(n,k)=>Array.from({length:n},()=>Array(k).fill(0n));
function closes(n,E){let R=Array(n).fill(0);for(const [a,b] of E)R[a]|=1<<b;for(let k=0;k<n;k++)for(let i=0;i<n;i++)if(R[i]>>k&1)R[i]|=R[k];return R.some((x,i)=>x>>i&1)?null:R;}
function hist(R,Q,cond){
 const n=R.length,K=Q.filter(x=>x[2]===2).length,F=mat(Math.max(1,n),K+1),seen=new Map(Q.map(([a,b,t])=>[Math.min(a,b)*n+Math.max(a,b),t]));
 let pred=Array(n).fill(0);for(let a=0;a<n;a++)for(let b=0;b<n;b++)if(R[a]>>b&1)pred[b]|=1<<a;
 function dfs(last,S,j,r,f,k){
  if(S===(1<<n)-1){if((cond.last==null||last===cond.last)&&r===cond.need&&!f)F[j][k]++;return;}
  for(let i=0;i<n;i++)if(!(S>>i&1)&&!(pred[i]&~S)&&(last>=0||cond.first==null||i===cond.first)){
   const ty=last<0?null:seen.get(Math.min(last,i)*n+Math.max(last,i));
   dfs(i,S|(1<<i),j+ +(last>=0&&!(R[last]>>i&1)),r+(ty===0?1:0),f+(ty===1?1:0),k+(ty===2?1:0));
  }
 }
 dfs(-1,0,0,0,0,0);return F;
}
function lift(n,E,Q,cond){
 const K=Q.filter(x=>x[2]===2).length,s=Q.length,D=Math.max(0,n-1)+s+1,A=mat(D,K+1);
 function recur(i,Ed,g,esign,poly){
  if(i===s){
   queries++;const R=closes(n,[...E,...Ed]);if(R===null){skipped++;return;}
   const H=hist(R,[],{...cond,need:0});if(H.every(x=>x[0]===0n))emptyQueries++;
   for(let j=0;j<H.length;j++)if(H[j][0])for(const [a,b,c] of poly)A[g+j+a][b]+=esign*c*H[j][0];return;
  }
  const [u,v,t]=Q[i];
  function mul(P,E){const M=new Map();for(const [a,b,c] of P)for(const [d,e,f] of E){let k=(a+d)*(K+1)+(b+e);M.set(k,(M.get(k)??0n)+c*f);}return [...M].filter(([,c])=>c).map(([k,c])=>[Math.floor(k/(K+1)),k%(K+1),c]);}
  if(t===0){
   recur(i+1,Ed,g+1,-esign,poly);
   recur(i+1,[...Ed,[u,v]],g+1,esign,poly);
   recur(i+1,[...Ed,[v,u]],g+1,esign,poly);
  } else if(t===1){
   recur(i+1,Ed,g,esign,poly);
   recur(i+1,[...Ed,[u,v]],g+1,-esign,poly);
   recur(i+1,[...Ed,[v,u]],g+1,-esign,poly);
  } else {
   recur(i+1,Ed,g,esign,mul(poly,[[0,0,1n],[1,1,-1n]]));
   const p=mul(poly,[[1,1,1n],[1,0,-1n]]);
   recur(i+1,[...Ed,[u,v]],g,esign,p);
   recur(i+1,[...Ed,[v,u]],g,esign,p);
  }
 }
 recur(0,[],0,1n,[[0,0,1n]]);
 for(let x=0;x<s;x++){for(let j=1;j<A.length;j++)for(let k=0;k<=K;k++)A[j][k]+=A[j-1][k];ck(A.at(-1).every(v=>v===0n),'nonexact division');A.pop();}
 return A;
}
function test(n,E,Q,cond={}){
 if(cond.first!=null||cond.last!=null)conditional++;
 const R=closes(n,E);
 ck(R!==null,'cyclic input');
 ck(n===0||Q.every(([a,b])=>a!==b&&!(R[a]>>b&1)&&!(R[b]>>a&1)),'nonincomparable mark');
 const H=hist(R,Q,{...cond,need:Q.filter(x=>x[2]===0).length}),X=lift(n,E,Q,cond);
 ck(same(X,H),'histogram mismatch '+JSON.stringify([n,E,Q,cond]));tests++;
}
test(0,[],[]);test(1,[],[],{first:0,last:0});
test(4,[[0,1],[2,3]],[[0,3,0],[0,2,1],[1,3,2],[1,2,2]]);
// Three required adjacencies on an induced cycle cannot all occur.
test(4,[],[[0,1,0],[1,2,0],[2,0,0],[2,3,2]]);
for(let p=0;p<180;p++){
 const n=2+rng(6),V=Array.from({length:n},(_,i)=>i),E=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(rng(4)===0)E.push([i,j]);
 const R=closes(n,E),M=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(!(R[i]>>j&1)&&!(R[j]>>i&1))M.push([i,j]);
 const m=Math.min(M.length,1+rng(5)),Q=[];for(let k=0;k<m;k++)Q.push([...M.splice(rng(M.length),1)[0],rng(3)]);
 test(n,E,Q);
 if(p%2===0)test(n,E,Q,{first:rng(n)});
 if(p%3===0)test(n,E,Q,{last:rng(n)});
 if(p%5===0)test(n,E,Q,{first:rng(n),last:rng(n)});
}
return {tests,queries,skipped,emptyQueries,conditional};
}

const out=replay();
if(JSON.stringify(out)!=='{"tests":370,"queries":22448,"skipped":4557,"emptyQueries":6536,"conditional":187}')throw Error('count changed');
console.log(JSON.stringify(out));
