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
function shorten(w,ell){let pad=Array(ell-1).fill(-1),v=pad.concat(w,pad),edges=new Map();for(let k=0;k+ell<=v.length;k++){let a=v.slice(k,k+ell-1).join(','),c=v[k+ell-1],b=v.slice(k+1,k+ell).join(',');if(!edges.has(a))edges.set(a,new Map());edges.get(a).set(c,b)}
 let z=pad.join(','),start=JSON.stringify([z,0,0]),Q=[start],seen=new Map([[start,null]]),end=null;
 for(let i=0;i<Q.length&&!end;i++){let cur=Q[i],[s,phase,flag]=JSON.parse(cur);for(let[c,t]of edges.get(s)||[]){if(c===-1&&phase===0||c!==-1&&phase===2)continue;let p=c===-1?2:1,f=flag||Number(c>0),next=JSON.stringify([t,p,f]);if(seen.has(next))continue;seen.set(next,[cur,c]);if(t===z&&p===2&&f){end=next;break;}Q.push(next);}}
 assert(end,'accept');let out=[];while(end!==start){let [old,c]=seen.get(end);if(c>=0)out.push(c);end=old}out.reverse();
 let p2=pad.concat(out,pad);for(let k=0;k+ell<=p2.length;k++){let a=p2.slice(k,k+ell-1).join(','),c=p2[k+ell-1];assert(edges.get(a)?.has(c),'new substring');}
 assert(out.some(x=>x>0),'nonchain');return out;}
function localObjective(w,D,R){let b=2*D-1,n=w.length,p=decode(w,b),mx=[0n,1n];for(let i=0;i<n;i++){if(!w[i])continue;let a=Math.max(0,i-R),z=Math.min(n,i+b+R+1),P=dp(induced(p,a,z));for(let d=1;d<=b;d++)if(w[i]>>(d-1)&1){let [s,t]=P.p(i-a,i+d-a);if(s*2n>t)s=t-s;if(s*mx[1]>mx[0]*t)mx=[s,t];}}return mx}
let n0=0,n1=0,checks=0,improved=0,best=null;for(let t=0;t<60;t++){let n=70+Math.floor(rng()*160),pr=t<4?range(n).map(j=>j<2?0n:(1n<<BigInt(j-1))-1n):randomPoset(n,1+Math.floor(rng()*3)),D=degree(pr);if(!D)continue;let b=2*D-1,R=2*D,ell=2*R+b+1,w=masks(pr,b),u=shorten(w,ell);assert(degree(decode(u,b))<=D,'degree');let x=localObjective(w,D,R),y=localObjective(u,D,R);assert(y[0]*x[1]<=x[0]*y[1],'objective');n0+=w.length;n1+=u.length;checks++;if(u.length<w.length){improved++;if(!best||n/u.length>best.before/best.after)best={D,before:n,after:u.length};}}
console.log({checks,oldTotal:n0,newTotal:n1,improved,best});