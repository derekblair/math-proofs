import assert from 'node:assert/strict';
const fixtures = [[6,[[1,0],[3,5],[3,2],[1,4],[4,0],[5,4],[2,5]]],[4,[[2,1],[0,1],[0,3],[2,3]]],[4,[[2,3],[2,0],[1,0],[3,1]]],[10,[[4,8],[8,2],[7,2],[7,5],[0,4],[3,7],[9,0],[6,9],[5,1],[6,5],[8,1],[9,3],[4,6]]],[8,[[6,5],[7,3],[5,3],[0,5],[4,1],[1,2],[4,0],[6,4],[7,6],[2,7]]],[8,[[4,6],[0,7],[7,4],[6,1],[5,0],[5,1],[5,2],[6,3],[4,2],[7,3]]],[10,[[8,0],[1,6],[7,2],[9,0],[8,2],[4,5],[7,5],[7,1],[3,4],[6,5],[6,3],[8,9],[4,9]]],[10,[[6,8],[4,2],[4,6],[1,9],[5,2],[8,5],[9,0],[7,8],[3,9],[3,5],[0,1],[7,4],[6,7]]]];
const psigs=new Set();
for (const [n,E] of fixtures) {
 const A=Array.from({length:n},()=>[]);for(const[a,b]of E){A[a].push(b);A[b].push(a)};
 const hs=Array(16).fill(0),ts=Array(3).fill(0),full=(1<<n)-1;
 for(let src=0;src<4;src++){
  function path(u,mask){if(mask===full){if(u>src&&u<4)hs[4*src+u]++;return}
  for(const v of A[u])if(!(mask&(1<<v)))path(v,mask|(1<<v));}
  path(src,1<<src);
 }
 for(let mask=0;mask<1<<E.length;mask++){
  let m=mask,c=0;while(m){m&=m-1;c++};if(c!==n-2)continue;
  const F=Array.from({length:n},()=>[]);
  for(let i=0;i<E.length;i++)if(mask&(1<<i)){const[a,b]=E[i];F[a].push(b);F[b].push(a)}
  if(F.some((B,i)=>B.length!==(i<4?1:2)))continue;
  let seen=0;
  function walk(src){let prev=-1,u=src;do{if(seen&(1<<u))throw Error('repeat');seen|=1<<u;
  let v=F[u].find(w=>w!==prev);prev=u;u=v;if(u===undefined)return prev;}while(true)}
  const b=walk(0);const c2=[1,2,3].find(x=>x!==b);walk(c2);
  if(seen===full)ts[b-1]++;
 }
 const ps=[hs[1],hs[2],hs[3]],qs=[hs[11],hs[7],hs[6]];
 for(let i=0;i<3;i++)for(const h of [ps[i],qs[i]])if((h&1)!==((ts[(i+1)%3]+ts[(i+2)%3])&1))throw Error(JSON.stringify({E,ps,qs,ts}));
 const sig=ts.map(x=>x&1);
 psigs.add(sig.join(''));
 // Each pure pairing has one two-path state and a path for cross-pair endpoints.
 for(let i=0;i<3;i++) {
  assert.equal(ps[i]%2,sig.reduce((v,x,j)=>j===i?v:v^x,0));
  assert.equal(qs[i]%2,sig.reduce((v,x,j)=>j===i?v:v^x,0));
 }
}
assert.equal(psigs.size,8);
console.log({ fixtures: fixtures.length, paritySignatures: [...psigs].sort() });
