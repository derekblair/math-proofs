'use strict';
function check(c,m){if(!c)throw Error(m);}
function mod(a,p){let r=a%BigInt(p);return r<0n?r+BigInt(p):r;}
function bitlen(x){if(x<0n)x=-x;return x===0n?0:x.toString(2).length;}
let primes=[2];function primeAt(i){while(primes.length<=i){let p=primes.at(-1)+1;for(;;p++){let ok=true;for(let q of primes){if(q*q>p)break;if(p%q===0){ok=false;break;}}if(ok){primes.push(p);break;}}}return primes[i];}
function literal(n,E){let A=Array.from({length:n},()=>[]),W=new Map;for(let i=0;i<E.length;i++){let [u,v]=E[i];A[u].push([v,i]);A[v].push([u,i]);}function dfs(R,w,M){if(!R){if(!W.has(w))W.set(w,M.slice());return;}let u=31-Math.clz32(R&-R);for(let [v,i]of A[u])if(R&(1<<v))dfs(R^(1<<u)^(1<<v),w+E[i][2],M.concat(i));}dfs((1<<n)-1,0n,[]);return W;}
function validateMatching(n,E,M){let seen=new Set,w=0n;for(let i of M){let [u,v,a]=E[i];check(!seen.has(u)&&!seen.has(v),'matching overlap');seen.add(u);seen.add(v);w+=a;}check(seen.size===n,'matching coverage');return w;}
// Slow independent exact DP, standing in for the modular feasibility and witness oracle.
// This replay tests the wrapper, not Goel's asymptotic PIT backend.
function modularOracle(n,E,p,accept){let A=Array.from({length:n},()=>[]);for(let i=0;i<E.length;i++){let [u,v]=E[i];A[u].push([v,i]);A[v].push([u,i]);}let memo=new Map([[0,new Map([[0n,[]]])]]);
 function dp(R){if(memo.has(R))return memo.get(R);let u=31-Math.clz32(R&-R),res=new Map;for(let [v,i]of A[u])if(R&(1<<v))for(let [w,M]of dp(R^(1<<u)^(1<<v))){let z=mod(w+E[i][2],p);if(!res.has(z))res.set(z,[i,...M]);}memo.set(R,res);return res;}
 for(let [z,M] of dp((1<<n)-1))if(accept(z)){check(mod(validateMatching(n,E,M),p)===z,'modular witness');return M;}return null;
}
function targeted(n,E,t){let seen=new Set,queries=0,maxPrime=0,last=-1;
 for(;;){let p;do{p=primeAt(++last);}while([...seen].some(w=>mod(w-t,p)===0n));queries++;maxPrime=p;
  let M=modularOracle(n,E,p,z=>z===mod(t,p));if(M===null)return {yes:false,queries,maxPrime};
  let w=validateMatching(n,E,M);if(w===t)return {yes:true,w,M,queries,maxPrime};
  check(!seen.has(w),'false weight repeated');seen.add(w);
 }
}
function enumerate(n,E){let known=new Map,queries=0,maxPrime=0;
 // For all possible perfect matching weights, each |w| <= n/2 * max|edge weight|.
 let maxAbs=E.reduce((s,e)=>{let t=e[2]<0n?-e[2]:e[2];return t>s?t:s;},0n),B=bitlen(BigInt(n)*maxAbs);
 for(;;){let found=false;
  for(let i=0;i<known.size*B+1;i++){let p=primeAt(i);maxPrime=Math.max(maxPrime,p);queries++;let used=new Set([...known.keys()].map(w=>mod(w,p)));
   let M=modularOracle(n,E,p,z=>!used.has(z));if(M){let w=validateMatching(n,E,M);check(!known.has(w),'enumerator repetition');known.set(w,M);found=true;break;}
  }
  if(!found)return {known,queries,maxPrime,B};
 }
}
let seed=328421;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n;}
function fixtures(n,i,huge=false){let shift=huge?(1n<<BigInt(80+i%61))+3n:1n,offset=huge?-(1n<<BigInt(67+i%21)):0n,E=[];
 for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)if(rnd(10)<7)E.push([u,v,shift*BigInt(rnd(7)-3)+offset+BigInt(rnd(3)-1)]);
 return E;
}
function pack(B,a){let v=0n;for(let i=a.length-1;i>=0;i--)v=a[i]+B*v;return v;}
let total=0,quer=0,maxP=0,enumerated=0,eq=0,eqP=0,vectorFixtures=0,vectorTests=0,gapChecks=0,maxTrials=0;
for(let i=0;i<240;i++){let n=4+2*rnd(4),E=fixtures(n,i,i%2===0),W=literal(n,E);let vals=[...W.keys()];for(let t of [vals.length?vals[rnd(vals.length)]:0n,BigInt(rnd(100)-50),vals.length?vals[rnd(vals.length)]+1n:1n]){
 let r=targeted(n,E,t);check(r.yes===W.has(t),'target result mismatch');check(r.queries<=W.size+1,'query bound');total++;quer+=r.queries;maxP=Math.max(maxP,r.maxPrime);maxTrials=Math.max(maxTrials,r.queries);
 }}
for(let i=0;i<52;i++){let n=4+2*rnd(3),E=fixtures(n,i,i%13===0),W=literal(n,E),r=enumerate(n,E);check(W.size===r.known.size&&[...W.keys()].every(w=>r.known.has(w)),'full support mismatch');for(let [w,M]of r.known)check(validateMatching(n,E,M)===w,'enumerated witness');enumerated+=W.size;eq+=r.queries;eqP=Math.max(eqP,r.maxPrime);}
for(let i=0;i<75;i++){let n=4+2*rnd(3),d=2+rnd(5),L=(1n<<BigInt(64+i%11))+19n,V=[];
 for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)if(rnd(10)<7)V.push([u,v,Array.from({length:d},()=>BigInt(rnd(5)-2)*L+BigInt(rnd(5)-2))]);
 let R=BigInt(n)*(2n*L+2n),B=2n*R+1n,E=V.map(([u,v,w])=>[u,v,pack(B,w)]),W=literal(n,E),vals=[...W.keys()];
 // Decode actual witnesses independently by summing vectors componentwise.
 let sums=new Set;for(let [w,M]of W){let a=Array(d).fill(0n);for(let j of M)for(let k=0;k<d;k++)a[k]+=V[j][2][k];check(pack(B,a)===w,'radix linearity');sums.add(a.join(','));vectorTests++;}
 check(sums.size===W.size,'radix injection');
 for(let t of [vals.length?vals[rnd(vals.length)]:0n,pack(B,Array(d).fill(1n))]){let r=targeted(n,E,t);check(r.yes===W.has(t),'vector target');vectorFixtures++;quer+=r.queries;maxP=Math.max(maxP,r.maxPrime);}
}
for(let r=2;r<=14;r++){let N=1<<r;for(let p=2;p<=N;p++){check(N-p>=0&&N-p<N&&(N-p)%p===N%p,'gap modular false positive');gapChecks++;}}
let groupFixtures=0,groupLifted=0,groupResidues=0,groupQueries=0;
for(let i=0;i<24;i++){
 let n=4+2*rnd(3),d=1+rnd(3),Q=Array.from({length:d},(_,j)=>(1n<<BigInt(52+i%8+j))+BigInt(5+j*2)),V=[];
 for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)if(rnd(10)<6)V.push([u,v,Q.map(q=>mod(BigInt(rnd(5)-2),q))]);
 let B=BigInt(n)*Q.reduce((a,b)=>a>b?a:b,1n)+1n,E=V.map(([u,v,w])=>[u,v,pack(B,w)]),I=literal(n,E),res=new Set;
 for(let [w,M]of I){let z=Array(d).fill(0n);for(let j of M)for(let k=0;k<d;k++)z[k]+=V[j][2][k];check(pack(B,z)===w,'group lift packing');res.add(z.map((x,k)=>mod(x,Q[k])).join(','));}
 check(I.size<=res.size*(n/2)**d,'group lift support bound');
 let R=enumerate(n,E);check(R.known.size===I.size&&[...I.keys()].every(w=>R.known.has(w)),'group adaptive enumeration');
 groupFixtures++;groupLifted+=I.size;groupResidues+=res.size;groupQueries+=R.queries;
}
let cycleFixtures=0,cycleSupports=0,cycleMatchings=0,cycleSubsets=0;
for(let it=0;it<80;it++){
 let n=3+rnd(3),E=fixtures(n,it,it%3===0),expected=new Set;
 for(let m=0;m<1<<E.length;m++){let d=Array(n).fill(0),w=0n;for(let i=0;i<E.length;i++)if(m>>i&1){let [u,v,z]=E[i];d[u]++;d[v]++;w+=z;}if(d.every(x=>x===0||x===2))expected.add(w);cycleSubsets++;}
 const G=[];for(let v=0;v<n;v++)G.push([2*v,2*v+1,0n]);
 for(let i=0;i<E.length;i++){let [u,v,w]=E[i],a=2*n+4*i,b=a+1,c=a+2,d=a+3;
  G.push([2*u,a,0n],[2*u+1,a,0n],[a,b,0n],[b,c,w],[c,d,0n],[d,2*v,0n],[d,2*v+1,0n]);}
 let N=2*n+4*E.length,A=Array.from({length:N},()=>[]),found=new Set;
 for(let [u,v,w]of G){A[u].push([v,w]);A[v].push([u,w]);}
 function dfs(R,w){if(R===0n){found.add(w);cycleMatchings++;return;}let u=0;while(!(R&(1n<<BigInt(u))))u++;let S=R^(1n<<BigInt(u));for(let [v,a]of A[u])if(S&(1n<<BigInt(v)))dfs(S^(1n<<BigInt(v)),w+a);}
 dfs((1n<<BigInt(N))-1n,0n);
 check(found.size===expected.size&&[...found].every(w=>expected.has(w)),'cycle gain support');
 cycleFixtures++;cycleSupports+=found.size;
}
console.log(JSON.stringify({cycleFixtures,cycleSupports,cycleMatchings,cycleSubsets,groupFixtures,groupLifted,groupResidues,groupQueries,targetTests:total,queryCalls:quer,maxPrime:maxP,maxTrials,enumerationFixtures:52,enumerated,enumerationQueries:eq,enumerationMaxPrime:eqP,vectorTargetTests:vectorFixtures,vectorWeightChecks:vectorTests,gapChecks}));
