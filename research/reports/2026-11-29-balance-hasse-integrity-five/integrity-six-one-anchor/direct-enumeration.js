"use strict";

function replay() {
  function bits(s){const a=[];for(let m=s;m;m&=m-1)a.push(31-Math.clz32(m&-m));return a;}
  const idx=n=>Array.from({length:n},(_,i)=>i);
  function close(p){const q=p.slice();for(let k=0;k<q.length;k++)for(let j=0;j<q.length;j++)if(q[j]&(1<<k))q[j]|=q[k];return q;}
  function up(p){const r=Array(p.length).fill(0);for(let i=0;i<p.length;i++)for(const j of bits(p[i]))r[j]|=1<<i;return r;}
  function H(p){return p.map(r=>bits(r).reduce((a,j)=>a&~p[j],r));}
  function perms(a){return a.length?a.flatMap((x,i)=>perms(a.filter((_,j)=>j!==i)).map(b=>[x,...b])):[[]];}
  const PERM=idx(6).map(n=>perms(idx(n)));
  function rootType(p,h,r){
   const U=up(h),target=((1<<p.length)-1)^(1<<r);
   if(!(h[r]||U[r]))return;
   let s=target&-target,old=0;
   while(s!==old){old=s;for(const v of bits(s))s|=(h[v]|U[v])&target;}
   if(s!==target)return;
   const rest=bits(target);let best=Infinity,out;
   for(const q of PERM[rest.length]){
     const order=[r,...q.map(x=>rest[x])],map=Array(p.length);
     order.forEach((v,i)=>map[v]=i);
     const a=order.map(v=>bits(p[v]).reduce((x,b)=>x|(1<<map[b]),0));
     const key=a.reduce((s,r)=>s*(1<<p.length)+r,0);
     if(key<best){best=key;out=a;}
   }
   return [best,out];
  }
  function vg(P,stable=true){
   const U=up(P);
   const chain=s=>bits(s).every(u=>!(s&~(P[u]|U[u]|(1<<u))));
   for(let u=stable?1:0;u<P.length;u++)for(let v=u+1;v<P.length;v++){
     if((P[u]|U[u])&(1<<v))continue;
     if(stable&&((P[u]&1)!==(P[v]&1)||(U[u]&1)!==(U[v]&1)))continue;
     if(P[u]===P[v]&&chain(U[u]&~U[v])&&chain(U[v]&~U[u]))return true;
     if(U[u]===U[v]&&chain(P[u]&~P[v])&&chain(P[v]&~P[u]))return true;
   }
   return false;
  }
  function join(parts){
   const P=[0];let o=0;
   for(const T of parts){
     const shift=x=>((x&~1)<<o)|(x&1);
     P[0]|=shift(T[0]);for(let i=1;i<T.length;i++)P.push(shift(T[i]));o+=T.length-1;
   }
   return close(P);
  }
  function pop(s){let q=0;for(let m=s;m;m&=m-1)q++;return q;}
  function local(P){
   const f=(1<<P.length)-1,d=new Float64Array(f+1),u=new Float64Array(f+1),a=Array(P.length).fill(0);
   d[0]=1;u[f]=1;
   for(let s=f-1;s>=0;s--)for(const i of bits(f^s))if((P[i]&s)===P[i])u[s]+=u[s|(1<<i)];
   for(let s=0;s<=f;s++)if(d[s]){
     if(!(s&1)&&(P[0]&s)===P[0])a[pop(s)]+=d[s]*u[s|1];
     for(const i of bits(f^s))if((P[i]&s)===P[i])d[s|(1<<i)]+=d[s];
   }
   return a;
  }
  function event(P,a,b){const q=P.slice();q[b]|=1<<a;return local(q);}
  function robust(P){
   const total=local(P),U=up(P);
   for(let a=0;a<P.length;a++)for(let b=a+1;b<P.length;b++){
     if((P[a]|U[a])&(1<<b))continue;
     const e=event(P,a,b);
     if(total.every((x,i)=>x<=3*e[i]&&3*e[i]<=2*x))return true;
   }
   return false;
  }
  const forms=idx(7).map(()=>new Map);
  function grow(P){
   if(P.length>1){
     const h=H(P);
     for(let i=0;i<P.length;i++){const T=rootType(P,h,i);if(T)forms[P.length].set(T[0],T[1]);}
   }
   if(P.length===6)return;
   for(let m=0;m<(1<<P.length);m++)if(!P.some((r,i)=>(m&(1<<i))&&(r&~m))){P.push(m);grow(P);P.pop();}
  }
  
  for(let n=2;n<=6;n++){
    const pairs=idx(n).flatMap(j=>idx(j).map(i=>[i,j]));
    for(let mask=0;mask<1<<pairs.length;mask++){
      const p=Array(n).fill(0);
      for(const k of bits(mask))p[pairs[k][1]]|=1<<pairs[k][0];
      if(close(p).some((q,i)=>q!==p[i]))continue;
      const hp=H(p);for (let i=0;i<n;i++){
        const T=rootType(p,hp,i);
        if(T)forms[n].set(T[0],T[1]);
      }
    }
  }

  const types=[],stats=[];
  for(let i=2;i<=6;i++){
   const v=[...forms[i].values()].filter(p=>!vg(p));
   const r=v.filter(p=>!robust(p));
   stats.push([i-1,forms[i].size,v.length,r.length]);types.push(...r);
  }
  const edges=types.map(()=>new Set);
  let vgc=0,rb=0;
  for(let j=1;j<types.length;j++)for(let i=0;i<j;i++){
   const p=join([types[i],types[j]]);
   if(vg(p)){vgc++;continue;}
   if(robust(p)){rb++;continue;}
   edges[i].add(j);edges[j].add(i);
  }


  function checkLiteral(P){
   const n=P.length, F=(1n<<BigInt(n))-1n, memo=new Map([[F,1n]]);
   const bit=P.map((_,i)=>1n<<BigInt(i));
   function extensions(mask){
     if(memo.has(mask))return memo.get(mask);
     let z=0n;
     for(let i=0;i<n;i++)if(!(mask&bit[i])&&(P[i]&mask)===P[i])z+=extensions(mask|bit[i]);
     memo.set(mask,z);return z;
   }
   return extensions(0n);
  }
  const verified=[];
  const fact=[1n];
  function factorial(n){
   while(fact.length<=n)fact.push(fact.at(-1)*BigInt(fact.length));
   return fact[n];
  }
  function chooseBig(n,k){return factorial(n)/(factorial(k)*factorial(n-k));}
  function factor(a,b){
   const n=a.length-1,m=b.length-1,t=Array(n+m+1).fill(0n);
   for(let i=0;i<=n;i++)if(a[i])for(let j=0;j<=m;j++)if(b[j]){
     t[i+j]+=a[i]*b[j]*chooseBig(i+j,i)*chooseBig(n-i+m-j,n-i);
   }
   return t;
  }
  function total(a){return a.reduce((s,x)=>s+x,0n);}
  function eventsQ(types,S,counts,unknown,statistics){
   const L=[[0,0]],P=[0n];let offset=0;
   for(let i=0;i<S.length;i++){
     const T=types[S[i]], lift=m=>(BigInt(m&~1)<<BigInt(offset))|BigInt(m&1);
     P[0]|=lift(T[0]);
     for(let j=1;j<T.length;j++){P.push(lift(T[j]));L.push([i,j]);}
     offset+=T.length-1;
   }
   const n=P.length,F=(1n<<BigInt(n))-1n, B=Array.from({length:n},(_,i)=>1n<<BigInt(i));
   for(let k=0;k<n;k++)for(let i=0;i<n;i++)if(P[i]&B[k])P[i]|=P[k];
   const U=Array(n).fill(0n);
   for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(P[i]&B[j])U[j]|=B[i];
   const list=[];
   const isChain=s=>B.every((b,i)=>!(b&s)||!(s&~(P[i]|U[i]|b)));
   for(let u=0;u<n;u++)for(let v=u+1;v<n;v++){
     if((P[u]|U[u])&B[v])continue;
     if((P[u]===P[v]&&isChain(U[u]&~U[v])&&isChain(U[v]&~U[u])) ||
        (U[u]===U[v]&&isChain(P[u]&~P[v])&&isChain(P[v]&~P[u]))){statistics.veryGood++;return true;}
     list.push([u,v]);
   }
   if(!list.length){statistics.chains++;return true;}
   
   const limits=S.map(t=>counts[t]);
   const E=total(limits.reduce(factor,[1n]));
   const other=new Map;
   list.sort(([u,v],[x,y])=>Number(u!==0&&L[u][0]!==L[v][0])-Number(x!==0&&L[x][0]!==L[y][0]));
   for(const [u,v] of list){
     let [i,a]=L[u],[j,b]=L[v];
     if(!u){i=j;a=0;}
     if(i>j)throw Error("local component order");
     const k=i+","+j, key=S[i]+","+S[j]+","+a+","+b;
     let e=unknown.get(key);
     if(e===undefined){
       e=(i===j?event(types[S[i]],a,b):event(join([types[S[i]],types[S[j]]]),a,b+types[S[i]].length-1)).map(BigInt);
       unknown.set(key,e);
     }
     if(!other.has(k))other.set(k,limits.filter((_,a)=>a!==i&&a!==j).reduce(factor,[1n]));
     const c=total(factor(other.get(k),e));
     statistics.pairs++;
     if(E<=3n*c&&3n*c<=2n*E){
     statistics.exact++;
     const A=P.slice();
     A[v]|=1n<<BigInt(u);
     if(checkLiteral(P)!==E || checkLiteral(A)!==c)throw Error("independent global count");
     verified.push({n,S,components:S.map(i=>types[i]),pair:[u,v],E:String(E),c:String(c)});
     return true;
   }
   }
   return false;
  }

  const card={};
  const statistics={all:0,veryGood:0,chains:0,exact:0,pairs:0}, hist={},unknown=new Map;
  const count=types.map(t=>local(t).map(BigInt));
  let max=0,missing=[];
  function scan(S,C,n){
   statistics.all++;card[S.length]=(card[S.length]||0)+1;max=Math.max(max,n);
   if(!eventsQ(types,S,count,unknown,statistics))missing.push({S,n});
   hist[n]=(hist[n]||0)+1;
   for(let j=0;j<C.length;j++){const i=C[j];scan([...S,i],C.slice(j+1).filter(x=>edges[i].has(x)),n+types[i].length-1);}
  }
  scan([],idx(types.length),1);
  if(missing.length||statistics.all!==1369||statistics.exact!==8||statistics.veryGood!==1325||statistics.chains!==36||max!==21||vgc!==6357||rb!==4227)throw Error("census regressions");
  return {stats,card,statistics,missing,hist,max,vgc,rb,cachedEvents:unknown.size,verified};
}

console.log(replay());

