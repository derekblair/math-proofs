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
function robustSearch(D,R,cap=200000){const b=2*D-1,ell=2*R+b+1,sz=1<<b,pc=x=>x.toString(2).replace(/0/g,'').length,pad=Array(ell-1).fill(-1),alphabet=range(sz).filter(x=>pc(x)<=D),start=JSON.stringify([pad,0,0]),Q=[start],seen=new Map([[start,null]]),cache=new Map();let edges=0,pruned=0,endpointChecks=0,windows=0;
 function valid(s,c){if(c<0){for(let t=1;t<=b;t++){let a=s.at(-t);if(a>=0&&a>>(t-1))return false;}return true;}let degree=pc(c);for(let t=1;t<=b;t++){let a=s.at(-t);if(a<0)continue;if(a>>(t-1)&1)degree++;else for(let d=1;d<=b-t;d++)if((a>>(t+d-1)&1)&&!(c>>(d-1)&1))return false;}return degree<=D;}
 function robust(w){if(w[R]<=0)return false;let a=0,z=w.length;while(w[a]<0)a++;while(w[z-1]<0)z--;let m=w.slice(a,z),pr=range(m.length).map(()=>0n);for(let j=0;j<m.length;j++)for(let i=0;i<j;i++)if(j-i>b||!(m[i]>>(j-i-1)&1))pr[j]|=1n<<BigInt(i);let P=dp(pr),L=a>0?0:D,U=z<w.length?m.length:m.length-D;
 const i=R-a;for(let d=1;d<=b;d++)if(w[R]>>(d-1)&1){let j=i+d;if(j>=m.length)throw Error('point');let allOK=true;for(let I of P.F[L].keys()){
   if(bit(I,i)||bit(I,j)){allOK=false;break;}
   let counts=new Map([[I,[1n,0n]]]);for(let k=L;k<U;k++){let next=new Map();for(let [X,[total,success]]of counts)for(let [v,Y]of P.T[k].get(X)){let c=next.get(Y)||[0n,0n];c[0]+=total;c[1]+=v===j&&!bit(X,i)?total:success;next.set(Y,c);}counts=next;}
   for(let [J,[e,p]]of counts){assert(bit(J,i)&&bit(J,j),'complete');endpointChecks++;if(3n*p<e||3n*p>2n*e){allOK=false;break;}}if(!allOK)break;
 }if(allOK)return true;}return false;}
 for(let qi=0;qi<Q.length;qi++){if(Q.length>cap)return {D,R,capHit:Q.length,processed:qi,edges,pruned,endpointChecks,windows};let cur=Q[qi],[s,phase,flag]=JSON.parse(cur);if(phase===2&&s.every(x=>x<0)){if(flag){let w=[];while(cur!==start){let [p,c]=seen.get(cur);if(c>=0)w.push(c);cur=p}w.reverse();return{D,R,states:Q.length,edges,pruned,endpointChecks,windows,avoiding:w};}continue;}
 for(let c of phase===0?alphabet:phase===1?alphabet.concat(-1):[-1]){if(!valid(s,c))continue;edges++;let w=s.concat(c),id=w.join(','),good=cache.get(id);if(good===undefined){good=robust(w);cache.set(id,good);windows++;}if(good){pruned++;continue;}let p=c<0?2:1,f=Number(flag||c>0),next=JSON.stringify([w.slice(1),p,f]);if(!seen.has(next)){seen.set(next,[cur,c]);Q.push(next);}}
 }
 return {D,R,states:Q.length,edges,pruned,endpointChecks,windows,proved:true};}
console.log(robustSearch(1,2));
console.log(robustSearch(2,4,400000));
console.log(robustSearch(3,6,400000));