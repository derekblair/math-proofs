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
function masks(pr,b){return pr.map((_,i)=>{let m=0;for(let j=i+1;j<pr.length;j++)if(!bit(pr[j],i)){assert(j-i<=b,'band');m|=1<<(j-i-1);}return m})}
function decode(w,b){const n=w.length,pr=range(n).map(()=>0n);for(let i=0;i<n;i++){for(let d=1;d<=b;d++)if((w[i]>>(d-1)&1)&&i+d>=n)throw Error('out of bounds');for(let j=i+1;j<n;j++)if(j-i>b||!(w[i]>>(j-i-1)&1))pr[j]|=1n<<BigInt(i);}for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(bit(pr[j],i))assert(!(pr[i]&~pr[j]),'transitive');return pr}
function majorityPrefixSearch(D,limit,cap,mode=2){const b=2*D-1,pc=x=>x.toString(2).replace(/0/g,'').length,alphabet=range(1<<b).filter(x=>pc(x)<=D);let propReject=0,visited=0,pruned=0,terminal=0,endpointChecks=0,lastDepth=0,unresolved=0,examples=[],depthStats={},halt=false;
function build(w){const pr=range(w.length).map(()=>0n);for(let j=0;j<w.length;j++)for(let i=0;i<j;i++)if(j-i>b||!(w[i]>>(j-i-1)&1))pr[j]|=1n<<BigInt(i);return pr}
function valid(w,c){let j=w.length,d=pc(c);for(let t=1;t<=Math.min(b,j);t++){let a=w[j-t];if(a>>(t-1)&1)d++;else for(let z=1;z<=b-t;z++)if(a>>(t+z-1)&1&&!(c>>(z-1)&1))return false;}return d<=D;}
function pending(w){let n=w.length;for(let i=Math.max(0,n-b);i<n;i++)if(w[i]>>(n-i-1))return true;return false;}
function prop(w){
 const m=w.length,n=m+b,vars=Array.from({length:n},()=>new Int8Array(b).fill(-1));
 for(let i=0;i<m;i++)for(let d=1;d<=b;d++)vars[i][d-1]=w[i]>>(d-1)&1;
 let change=true;
 while(change){change=false;
 for(let i=Math.max(0,m-2*b);i<n;i++){let d=0,unknown=[];for(let j=Math.max(0,i-b);j<i;j++){let x=vars[j][i-j-1];if(x===1)d++;else if(x===-1)unknown.push([j,i-j-1]);}
 for(let j=i+1;j<Math.min(n,i+b+1);j++){let x=vars[i][j-i-1];if(x===1)d++;else if(x===-1)unknown.push([i,j-i-1]);}
 if(d>D)return null;if(d===D)for(let [u,v]of unknown){vars[u][v]=0;change=true;}}
 for(let i=Math.max(0,m-2*b);i<n;i++)for(let k=i+2;k<Math.min(n,i+b+1);k++){let a=vars[i][k-i-1];if(a===0)continue;for(let j=i+1;j<k;j++){let x=vars[i][j-i-1],y=vars[j][k-j-1];if(x===1||y===1)continue;if(a===1){if(x===0&&y===0)return null;if(x===0&&y===-1){vars[j][k-j-1]=1;change=true;}if(y===0&&x===-1){vars[i][j-i-1]=1;change=true;}}else if(x===0&&y===0){vars[i][k-i-1]=0;change=true;break;}}}
 }return [...vars[m]];}
function sharpUpper(w,pr,J){let m=w.length,A=range(m).filter(v=>!bit(J,v)),r=A.length,N=1<<r,p=A.map(v=>A.reduce((z,u,j)=>bit(pr[v],u)?z|1<<j:z,0)),S=A.map(v=>v<m-b?0:w[v]>>(m-v-1)),F=Array.from({length:N},()=>Array(D+1).fill(0n));F[0][0]=1n;
 for(let x=0;x<N-1;x++){let mask=(1<<b)-1;for(let u=0;u<r;u++)if(!(x>>u&1))mask&=S[u];let c=Math.min(D,pc(mask)),sum=0n,pre=Array(D+1);for(let t=0;t<=D;t++){sum+=F[x][t];pre[t]=sum;}for(let u=0;u<r;u++)if(!(x>>u&1)&&!(p[u]&~x))for(let t=0;t<=c;t++)F[x|1<<u][t]+=pre[t];}return F[N-1].reduce((a,b)=>a+b,0n);}
function certificate(w,complete){let pr=build(w),P=dp(pr),m=w.length,U=complete?m:Math.max(0,m-D);if(U<1)return false;let Js=[...P.F[U].keys()],a=Js.map(J=>P.B[U].get(J)),h=Js.map(J=>sharpUpper(w,pr,J)),den=Js.map(J=>P.F[U].get(J)),pairs=[];
 for(let j=1;j<m;j++)for(let i=Math.max(0,j-b);i<j;i++)if(!bit(pr[j],i)&&Js.some(J=>bit(J,j)))pairs.push([i,j]);
 function okay(v){let s=0n;for(let k=0;k<Js.length;k++){endpointChecks++;let x=v[k];s+=x*(x<0n?h[k]:a[k]);}return s>=0n;}
 let rows=[];
 for(let [i,j]of pairs){let cnt=new Map([[0n,0n]]);for(let k=0;k<U;k++){let nx=new Map();for(let [I,opts]of P.T[k]){let v=cnt.get(I)||0n;for(let [u,J]of opts){const c=u===j&&!bit(I,i)?P.F[k].get(I):v;nx.set(J,(nx.get(J)||0n)+c)}}cnt=nx;}
   let row=Js.map((J,k)=>3n*(cnt.get(J)||0n)-den[k]);if(okay(row))return true;rows.push(row);}
 if(mode>=2)for(let i=0;i<rows.length;i++)for(let j=i+1;j<rows.length;j++)for(let [x,y]of [[1n,1n],[1n,2n],[2n,1n],[1n,3n],[3n,1n]])if(okay(rows[i].map((a,k)=>x*a+y*rows[j][k])))return true;
 return false;}
function go(w){if(halt)return;visited++;lastDepth=Math.max(lastDepth,w.length);depthStats[w.length]=(depthStats[w.length]||0)+1;if(visited>=cap){halt=true;return;}let p=pending(w);if(!p){terminal++;if(!certificate(w,true)){examples.push({counterexample:w});halt=true;}return;}let forced=prop(w);if(!forced){propReject++;return;}if(certificate(w,false)){pruned++;return;}if(w.length>=limit){unresolved++;if(examples.length<3)examples.push(w);return;}for(let c of alphabet){if(forced.every((z,i)=>z<0||z===(c>>i&1))&&valid(w,c))go(w.concat(c));if(halt)return;}}
for(let c of alphabet)if(c)go([c]);return{D,limit,propReject,visited,terminal,pruned,unresolved,endpointChecks,lastDepth,depthStats,halt,proved:!halt&&!unresolved,examples};}
console.log(majorityPrefixSearch(3,20,500000));console.log(majorityPrefixSearch(4,20,250000));