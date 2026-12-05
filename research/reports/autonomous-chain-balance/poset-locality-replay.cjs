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
let dpChecks=0,blockChecks=0,locChecks=0,nontrivial=0,windows=0,maxStates=0;
function blockCheck(P,k){let {D,F,T}=P,L=2*D;if(!D||k+L>P.n)return;const C=(1n<<BigInt(k+D))-1n;
 for(let I of F[k].keys()){assert((I&~C)===0n,'I subset C');let counts=new Map([[I,1n]]),a=0n;for(let t=k;t<k+L;t++){let next=new Map();for(let [J,s]of counts)for(let [_,K]of T[t].get(J))next.set(K,(next.get(K)||0n)+s);counts=next;if(t+1===k+D)a=counts.get(C); }
 let cen=new Map([[C,1n]]);for(let t=k+D;t<k+L;t++){let next=new Map();for(let [J,s]of cen)for(let [_,K]of T[t].get(J))next.set(K,(next.get(K)||0n)+s);cen=next;}
 for(let J of F[k+L].keys()){assert((C&~J)===0n,'C subset J');let m=counts.get(J),b=cen.get(J);assert(m>=a*b&&m<=choose(L,D)*a*b,'factor');blockChecks++;}
 }}
for(let t=0;t<180;t++){const n=3+Math.floor(rng()*6),pr=randomPoset(n,Math.min(3,n-1)),P=dp(pr),Q=literal(pr);assert(P.N===Q.N,'count');for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){assert(P.p(i,j)[0]===Q.p(i,j)[0],'pair');dpChecks++;}if(P.D)for(let k=0;k+2*P.D<=n;k++)blockCheck(P,k);}
function checkWindows(pr,dWanted=0){const P=dp(pr),{n,D}=P;if(!D)return;maxStates=Math.max(maxStates,...P.F.map(m=>m.size));for(let k=0;k+2*D<=n;k+=Math.max(1,Math.floor(n/9)))blockCheck(P,k);let C=choose(2*D,D),b=2*D-1;const pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<Math.min(n,i+b+1);j++)if(!bit(pr[j],i))pairs.push([i,j]);
 for(let z=0;z<Math.min(24,pairs.length);z++){const [i,j]=pairs[Math.floor(rng()*pairs.length)];for(let q of [1,2,4,8,16,32]){let R=2*D*(q+1),a=Math.max(0,i-R),bb=Math.min(n,j+R+1);if(a===0&&bb===n)continue;let Q=dp(induced(pr,a,bb));let [p,pd]=P.p(i,j),[r,rd]=Q.p(i-a,j-a);let err=abs(p*rd-r*pd),den=pd*rd,f=2n*(C-1n)**BigInt(q),g=C**BigInt(q);assert(err*g<=den*f,'local');locChecks++;if(f<g)nontrivial++;if(err>0n)windows++;}}
}
for(let n of [40,90,170,360]){const pr=range(n).map(j=>j<2?0n:(1n<<BigInt(j-1))-1n);checkWindows(pr);}
for(let t=0;t<28;t++){let n=35+Math.floor(rng()*38);checkWindows(randomPoset(n,1+Math.floor(rng()*3)));}
console.log({dpChecks,blockChecks,locChecks,nontrivial,nonzeroWindowDifferences:windows,maxStates});