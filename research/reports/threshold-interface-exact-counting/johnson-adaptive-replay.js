
let seed=8127403;function rand(m){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%m;}
function ok(p,s){if(!p)throw Error(s);}
const bit=(x,i)=>(x>>>i)&1;
function wt(x){let z=0;while(x){x&=x-1;z++;}return z;}
const sw=(x,a,b)=>bit(x,a)===bit(x,b)?x:x^(1<<a)^(1<<b);
function DS(n){let a=Array.from({length:n},(_,i)=>i);function p(i){return a[i]===i?i:a[i]=p(a[i]);}return {p,u:(i,j)=>a[p(i)]=p(j)};}
function search(n,t,S,i,j,B){
  let out=[], q=[];
  function visit(k,x,w){
    if(out.length>B||w>t||w+n-k<t)return;
    let E=0;for(let s=0;s<(1<<(n-k));s++)if(w+wt(s)===t){let y=x|(s<<k);E+=(S[y]-S[sw(y,i,j)])**2;}
    q.push([k,E]); if(!E)return;
    if(k===n){out.push(x);return;}visit(k+1,x,w);visit(k+1,x|(1<<k),w+1);
  }
  visit(0,0,0);return out;
}
function profileCount(B,t){let g=Array(t+1).fill(0);g[0]=1;for(let C of B){let a=Array(t+1).fill(0);for(let i=0;i<=t;i++)for(let j=0;j<=C.length&&j<=i;j++)a[i]+=g[i-j];g=a;}return g[t];}
function find(n,t,S,B){
  let pairs=[], E=Array.from({length:n},()=>[]);
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let A=search(n,t,S,i,j,B);if(A.length<=B)pairs.push({i,j,A});}
  pairs.sort((x,y)=>x.A.length-y.A.length);let d=DS(n),ms=[];
  for(let e of pairs){let {i,j}=e;if(d.p(i)!==d.p(j)){d.u(i,j);E[i].push(j);E[j].push(i);ms.push(e);}}
  const G=new Map();for(let i=0;i<n;i++){let a=d.p(i);if(!G.has(a))G.set(a,[]);G.get(a).push(i);}
  const groups=[...G.values()].map(C=>{let out=[], V=new Set(C);
    while(V.size){let a=[...V].find(i=>E[i].filter(j=>V.has(j)).length<=1);ok(a!==undefined,"forest leaf order");V.delete(a);out.push(a);}
    return out;});
  return {groups,ms,Q:profileCount(groups,t)};
}
function adaptive(n,t,S){
  let B=0,best=null,lastQ=Infinity,runs=0;
  while(true){
    let A=2**(n/2)*Math.sqrt(B+1);if(best&&A>=best.cost)break;
    let obj=find(n,t,S,B);ok(obj.Q<=lastQ,"monotone Q");lastQ=obj.Q;
    if(!best||A+obj.Q<best.cost)best={...obj,cost:A+obj.Q,B};
    if(B>=(1<<n))break;B=B?B*2:1;runs++;
  }
  return {...best,runs};
}
function choose(n,k){if(k<0||k>n)return 0;let a=1;for(let i=1;i<=k;i++)a=a*(n-i+1)/i;return a;}
function repair(n,t,S,T,obj){
  let {groups,ms,Q}=obj,order=groups.flat(),mult=[],q=[],affected=new Map();
  let move=x=>order.reduce((p,i)=>(p<<1)|bit(x,i),0);
  let undo=x=>order.reduce((p,i,k)=>p|(bit(x,n-1-k)<<i),0);
  let lengths=groups.map(g=>g.length),quot=x=>groups.map(g=>g.reduce((s,i)=>s+bit(x,i),0)),out=0,P=0,checks=0,btests=0,overlaps=0,leavesTotal=0;
  let gens=ms.map(({i,j,A})=>{
    let p=order.indexOf(i),q=order.indexOf(j),a=Math.min(p,q),b=Math.max(p,q),bad=new Set(A.map(move));
    for(let x of A){let key=quot(x).join(",");if(!affected.has(key))affected.set(key,new Set());affected.get(key).add(move(x));}
    return {a,b,bad,orig:[i,j]};
  });
  function enumerate(Q){
    P++;const k=Q.join(","), want=affected.get(k);
    function volume(L,p,flag=-1,value=0){
      let v=1,pos=0;
      for(let b=0;b<lengths.length;b++){
        let k=Q[b],m=lengths[b];
        for(let j=0;j<m;j++,pos++){
          if(pos<L){let q=bit(p,L-1-pos);if(pos===flag&&q!==value)return 0;k--,k+=1-q;}
          else if(pos===flag)k-=value;
        }
        let f=Math.max(0,Math.min(m,L-(pos-m))),e=flag>=L&&pos-m<=flag&&flag<pos?1:0;
        v*=choose(m-f-e,k);
      }
      return v;
    }
    let rep=groups.reduce((x,g,j)=>x|g.slice(0,Q[j]).reduce((p,i)=>p|(1<<i),0),0);
    if(!want){if(S[rep]>=T)out+=volume(0,0);return;}
    let A=[];
    function leaf(L,p,marked){
      let v=volume(L,p);if(!v)return;
      if(!marked.length||L===n){A.push({L,p,v,lo:p<<(n-L),hi:((p+1)<<(n-L))-1});return;}
      const m=1<<(n-L-1);
      leaf(L+1,2*p,marked.filter(x=>!(x&m)));
      leaf(L+1,2*p+1,marked.filter(x=>x&m));
    }
    leaf(0,0,[...want]);leavesTotal+=A.length;
    const U=DS(A.length);
    function pos(x){let l=0,r=A.length;while(l<r){let m=(l+r)>>1;if(A[m].hi<x)l=m+1;else r=m;}return l;}
    for(const g of gens){
      const {a,b,bad}=g, I=[];
      for(let i=0;i<A.length;i++){
        const {p,L}=A[i];let add=(p,f=-1,u=0)=>I.push({p,L,i,f,u,lo:p<<(n-L),hi:((p+1)<<(n-L))-1});
        if(L<=a){add(p);}
        else if(L>b){add(sw(p,L-1-a,L-1-b));}
        else{let idx=L-1-a, v=bit(p,idx);add(p,b,v);add(p^(1<<idx),b,v);btests++;}
      }
      const events=I.flatMap(X=>[[X.lo,1],[X.hi+1,-1]]).sort((p,q)=>p[0]-q[0]||p[1]-q[1]);
      let depth=0;for(let [z,w] of events){depth+=w;ok(depth<=2,"inflated multiplicity");}
      for(const Z of I)for(let j=pos(Z.lo);j<A.length&&A[j].lo<=Z.hi;j++){
        const a=A[j],X=A[Z.i];overlaps++;
        const M=a.L>=Z.L?a:Z;if(!volume(M.L,M.p,Z.f,Z.u))continue;
        if(X.L===n&&bad.has(X.p)){ok(a.L===n,"both defect endpoints split");continue;}
        U.u(j,Z.i);
      }
    }
    const V=[];for(let x=0;x<1<<n;x++)if(quot(x).join(",")===k)V.push(move(x));
    let map=new Map(V.map((x,i)=>[x,i])),R=DS(V.length);
    for(let [i,x]of V.entries())for(let g of gens){
      let y=sw(x,n-1-g.a,n-1-g.b);if(S[undo(x)]===S[undo(y)])R.u(i,map.get(y));
    }
    for(let [i,x]of V.entries())for(let j=0;j<V.length;j++)ok((R.p(i)===R.p(j))===(U.p(pos(x))===U.p(pos(V[j]))),"compressed component exact");
    const pop=new Map(),re=new Map();
    for(let [i,a]of A.entries()){
      let root=U.p(i);pop.set(root,(pop.get(root)||0)+a.v);if(!re.has(root))re.set(root,V.find(x=>pos(x)===i));
    }
    for(let [root,v]of pop)if(S[undo(re.get(root))]>=T)out+=v;
    checks+=V.length;
  }
  function conv(j,r,A){if(j===groups.length){if(r===0)enumerate(A);return;}for(let a=0;a<=r&&a<=lengths[j];a++)conv(j+1,r-a,A.concat(a));}
  conv(0,t,[]);
  const brute=S.reduce((s,v,x)=>s+Number(wt(x)===t&&v>=T),0);
  ok(P===Q&&out===brute,"profile + accepted exact");
  return {checks,btests,overlaps,leavesTotal,profileCount:P};
}
let totals={cases:0,checks:0,btests:0,overlaps:0,leavesTotal:0,profileCount:0,budgetRounds:0};
for(let n=4;n<=10;n++)for(let rep=0;rep<12;rep++){
  let t=rep%3?Math.floor(n/2):1+rand(n-1),V=Array.from({length:1<<n},(_,i)=>i).filter(x=>wt(x)===t),g=Array.from({length:n},()=>rand(4));
  let S=Array.from({length:1<<n},(_,x)=>g.reduce((s,z,i)=>s+(bit(x,i)?(n+1)**z:0),0));
  for(let k=0;k<1+rep%7;k++)S[V[rand(V.length)]]+=1+rand(3000);
  let T=S[V[rand(V.length)]],obj=adaptive(n,t,S),A=repair(n,t,S,T,obj);
  totals.cases++;totals.budgetRounds+=obj.runs;
  for(let k in A)totals[k]+=A[k];
}
console.log(totals);

function pairOnSlice(n,t,x,k,g,h){
  const free=Array.from({length:n-k},(_,i)=>k+i),l=Math.floor(free.length/2),R=free.slice(l),L=free.slice(0,l);
  function table(A){let out=Array.from({length:A.length+1},()=>[]);
    for(let u=0;u<1<<A.length;u++){
      let p=0,q=0;
      for(let j=0;j<A.length;j++)if(bit(u,j)){p+=g.a[A[j]];q+=h.a[A[j]];}out[wt(u)].push([p,q]);}
    return out;
  }
  const U=table(L),V=table(R);let b=g.b,c=h.b;for(let i=0;i<k;i++)if(bit(x,i)){b-=g.a[i];c-=h.a[i];}
  let a=0;
  for(let w=0;w<U.length;w++){
    const z=t-wt(x)-w;if(z<0||z>=V.length)continue;
    let P=U[w].sort((x,y)=>x[0]-y[0]),Q=V[z].sort((x,y)=>y[0]-x[0]),j=0;
    const ys=[...new Set(Q.map(x=>x[1]))].sort((a,b)=>a-b),f=Array(ys.length+1).fill(0);
    function lb(y){let l=0,r=ys.length;while(l<r){let m=(l+r)>>1;if(ys[m]<y)l=m+1;else r=m;}return l;}
    for(let [p,q] of P){while(j<Q.length&&p+Q[j][0]>=b){for(let s=lb(Q[j][1])+1;s<f.length;s+=s&-s)f[s]++;j++;}
      let v=0;for(let s=lb(c-q);s>0;s-=s&-s)v+=f[s];a+=j-v;}
  }
  return a;
}
function evalScore(x,G){return G.reduce((s,g)=>s+(g.a.reduce((u,v,i)=>u+bit(x,i)*v,0)>=g.b?g.c:0),0);}
let prefixChecks=0;
for(let n=4;n<=10;n++)for(let it=0;it<22;it++){
  let G=Array.from({length:3},()=>({a:Array.from({length:n},()=>rand(17)-8),b:rand(17)-8,c:rand(11)-5})),i=rand(n),j=(i+1+rand(n-1))%n,t=rand(n+1),k=rand(n+1),p=rand(1<<k);
  const H=G.concat(G.map(g=>({...g,a:g.a.map((v,l)=>l===i?g.a[j]:l===j?g.a[i]:v),c:-g.c})));
  let E=0,v=0;for(let g of H)for(let h of H)E+=g.c*h.c*pairOnSlice(n,t,p,k,g,h);
  for(let x=p;x<1<<n;x+=1<<k)if(wt(x)===t)v+=(evalScore(x,G)-evalScore(sw(x,i,j),G))**2;
  ok(E===v,"moment expansion grouped dominance");prefixChecks++;
}
let robustCases=0,robustProfiles=0,robustAnomalyTests=0,fullMismatch=0;
for(let n=4;n<=11;n++)for(let it=0;it<7;it++){
  const P=Array.from({length:n},(_,j)=>Math.floor(j/3)),t=Math.floor(n/2),H=1n<<BigInt(5*n),
    T=H*(BigInt(rand(20))-H%31n)+H/2n,eta=H/BigInt(8*n*n),N=1<<n;
  const vol=Array.from({length:N},(_,x)=>x).filter(x=>wt(x)===t);
  const base=x=>P.reduce((s,p,j)=>s+BigInt(2**p)*BigInt(bit(x,j)),0n);
  const score=x=>H*base(x)+BigInt(x);
  const groups=[...new Set(P)].map(a=>P.map((v,j)=>v===a?j:-1).filter(j=>j>=0));
  for(const G of groups)for(let k=0;k+1<G.length;k++){
    let i=G[k],j=G[k+1],E=0n;for(let x of vol){let d=score(x)-score(sw(x,i,j));E+=d*d;if(bit(x,i)!==bit(x,j)){ok(d!==0n,"dense actual discrepancy");fullMismatch++;}}
    ok(E<=eta*eta,"zero large-edge records certified at root");
    const outliers=new Set();if(it%2===0){outliers.add(vol[rand(vol.length)]);outliers.add(vol[rand(vol.length)]);}
    const s=x=>score(x)+(outliers.has(x)?2n*H:0n),d=x=>s(x)-s(sw(x,i,j));
    let marked=[];
    function rec(x,k){let E=0n;for(let y=x;y<N;y+=1<<k)if(wt(y)===t){const z=d(y);E+=z*z;}
      if(E<=eta*eta)return;if(k===n){marked.push(x);return;}rec(x,k+1);rec(x+(1<<k),k+1);}
    rec(0,0);
    const ex=vol.filter(x=>d(x)**2n>eta*eta);
    ok(JSON.stringify(marked.sort((x,y)=>x-y))===JSON.stringify(ex),"large-score edge energy pruning");robustAnomalyTests++;
  }
  const Q=new Map();for(const x of vol){
    const k=groups.map(g=>g.reduce((s,j)=>s+bit(x,j),0)).join(",");
    if(!Q.has(k))Q.set(k,[]);Q.get(k).push(x);
  }
  for(const A of Q.values()){
    const s=score(A[0]);
    ok((s-T)**2n>(BigInt(2*n*n)*eta)**2n,"usable exact margin");
    ok(A.every(x=>(score(x)>=T)===(s>=T)),"robust leaf volume accepted label");robustProfiles++;
  }
  robustCases++;
}
console.log({prefixChecks,robustCases,robustProfiles,robustAnomalyTests,fullMismatch});