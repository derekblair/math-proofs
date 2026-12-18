const assert=(b,m)=>{if(!b)throw Error(m)};const range=n=>Array.from({length:n},(_,i)=>i);const bit=(x,i)=>!!(x>>BigInt(i)&1n);const abs=x=>x<0n?-x:x;
let seed=86421;const rng=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/2**32};const choose=(n,k)=>{let p=1n;for(let i=1;i<=k;i++)p=p*BigInt(n+1-i)/BigInt(i);return p};
function randomPoset(n,b){let pr=range(n).map(()=>0n);for(let j=1;j<n;j++)for(let i=0;i<j;i++)if(j-i>b||rng()<0.4)pr[j]|=1n<<BigInt(i)|pr[i];return pr}
function induced(pr,a,b){const z=(1n<<BigInt(b-a))-1n;return pr.slice(a,b).map(p=>(p>>BigInt(a))&z)}
function degree(pr){const n=pr.length,d=range(n).map(()=>0);for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(!bit(pr[j],i)){d[i]++;d[j]++;}return Math.max(...d,0)}
function dp(pr){const n=pr.length,D=degree(pr),full=(1n<<BigInt(n))-1n,F=[new Map([[0n,1n]])],T=[];
 for(let k=0;k<n;k++){let next=new Map(),trans=new Map();for(let [I,count]of F[k]){let opts=[];for(let j=Math.max(0,k-D);j<Math.min(n,k+D+1);j++)if(!bit(I,j)&&!(pr[j]&~I)){let J=I|1n<<BigInt(j);opts.push([j,J]);next.set(J,(next.get(J)||0n)+count);}trans.set(I,opts);}F.push(next);T.push(trans);}
 const B=Array(n+1);B[n]=new Map([[full,1n]]);for(let k=n-1;k>=0;k--){B[k]=new Map();for(let [I,opts]of T[k])B[k].set(I,opts.reduce((z,[j,J])=>z+B[k+1].get(J),0n));}
 assert(F[n].size===1&&F[n].get(full)===B[0].get(0n),'counts');const N=B[0].get(0n);
 function p(i,j){let C=0n;for(let k=Math.max(0,j-D);k<Math.min(n,j+D+1);k++)for(let[I,opts]of T[k])if(!bit(I,i))for(let[l,J]of opts)if(l===j)C+=F[k].get(I)*B[k+1].get(J);return[C,N]}
 return{n,D,F,B,T,N,p,pr};
}
function literal(pr){let n=pr.length,A=range(n).map(()=>range(n).map(()=>0n)),N=0n;function dfs(m,L){if(L.length===n){N++;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)A[L[j]][L[i]]++;return;}for(let i=0;i<n;i++)if(!bit(m,i)&&!(pr[i]&~m))dfs(m|1n<<BigInt(i),L.concat(i))}dfs(0n,[]);return{N,p:(i,j)=>[A[i][j],N]}}
function subset(pr,vs){return vs.map(v=>vs.reduce((m,u,i)=>bit(pr[v],u)?m|1n<<BigInt(i):m,0n))}
function upperInterleave(pr,vs,external,D){let a=vs.length,p=subset(pr,vs),N=1<<a,F=Array.from({length:N},()=>Array(D+1).fill(0n));F[0][0]=1n;let full=(1<<external.length)-1,S=vs.map(v=>external.reduce((m,u,i)=>!bit(pr[u],v)?m|(1<<i):m,0));for(let m=0;m<N-1;m++){let cut=full;for(let x=0;x<a;x++)if(!(m>>x&1))cut&=S[x];let c=Math.min(D,cut.toString(2).replace(/0/g,'').length),cum=0n;let prefix=Array(D+1);for(let t=0;t<=D;t++){cum+=F[m][t];prefix[t]=cum;}
 for(let j=0;j<a;j++)if(!(m>>j&1)&&!(p[j]&~BigInt(m)))for(let t=0;t<=c;t++)F[m|1<<j][t]+=prefix[t];}
return F[N-1].reduce((a,b)=>a+b,0n);}
let cases=0,weightChecks=0,nontrivial=0,strict=0,pairChecks=0,improved=0,exactUpper=0;
for(let t=0;t<440;t++){let n=5+Math.floor(rng()*12),pr=randomPoset(n,1+Math.floor(rng()*4)),P=dp(pr),D=P.D;if(!D)continue;
 for(let m=1;m<n;m++){let U=Math.max(0,m-D),V=Math.min(n,m+D),C=choose(2*D,D),Q=dp(induced(pr,0,m)),Js=[...Q.F[U].keys()];let S=0n;
 for(let[T,B]of P.B[V]){let vs=range(n).slice(m).filter(v=>bit(T,v));assert(range(m).every(v=>bit(T,v)),'T prefix');S+=dp(subset(pr,vs)).N*B;}
 let aa=[],cc=[],F=[];for(let J of Js){let a=Q.B[U].get(J),B=P.B[U].get(J),f=1n;for(let i=0;i<m;i++)if(!bit(J,i)){let r=0;for(let j=m;j<n;j++)if(!bit(pr[j],i))r++;f*=BigInt(1+r);}if(f>C)f=C;const up=upperInterleave(pr,range(m).filter(v=>!bit(J,v)),range(n).slice(m),D);assert(B>=a*S&&B<=a*S*f,'box');assert(up>=a&&up<=a*f&&B<=up*S,'sharp box');if(up<a*f)improved++;if(B===up*S)exactUpper++;weightChecks++;if(f<C)nontrivial++;if(B>a*S)strict++;aa.push(a);cc.push(up);F.push(Q.F[U].get(J));}
 for(let j=1;j<m;j++)for(let i=0;i<j;i++)if(!bit(pr[j],i)){let cnt=new Map([[0n,0n]]);for(let k=0;k<U;k++){let nx=new Map();for(let[I,opts]of Q.T[k])for(let[u,J]of opts){let x=u===j&&!bit(I,i)?Q.F[k].get(I):(cnt.get(I)||0n);nx.set(J,(nx.get(J)||0n)+x);}cnt=nx;}let low=0n,actual=0n;for(let k=0;k<Js.length;k++){let v=3n*(cnt.get(Js[k])||0n)-F[k];low+=v*(v<0n?cc[k]:aa[k]);actual+=v*P.B[U].get(Js[k]);}assert(low*S<=actual,'lower');let[p,e]=P.p(i,j);assert(actual<=3n*p-e,'event');pairChecks++;}
 cases++;
 }}
console.log({cases,weightChecks,productBetterThanBinomial:nontrivial,strictLowerGap:strict,pairChecks,improved,exactUpper});