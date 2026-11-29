function batched(P,L){
 const q=L.length, N=L.reduce((a,b)=>a+b,0n);
 const top=[],low=[],cov=P.map((row,i)=>row.map((r,j)=>r&&!row.some((z,k)=>z&&P[k][j])?j:-1).filter(j=>j>=0));
 for(let i=q-1;i>=0;i--){low[i]=cov[i].reduce((z,j)=>z>top[j]+1n?z:top[j]+1n,0n);top[i]=low[i]+L[i]-1n;}
 const memo=new Map(), sign=(a,b)=>a>b?1:a<b?-1:0;
 function rank([i,h],[j,k]){
  if(h!==k)return sign(h,k);if(i===j)return 0;
  let key=i*q+j;if(memo.has(key))return memo.get(key);
  let b=low[i]>low[j]?low[i]:low[j];
  const sig=(i)=>b>low[i]?[[i,b-1n]]:cov[i].map(j=>[j,top[j]]).sort((x,y)=>rank(y,x));
  let a=sig(i), d=sig(j),z=0;
  for(let k=0;k<Math.min(a.length,d.length)&&!z;k++)z=rank(a[k],d[k]);
  if(!z)z=sign(a.length,d.length)||sign(i,j);
  memo.set(key,z);memo.set(j*q+i,-z);return z;
 }
 const h=top.slice(), out=[];let last=-1, iterations=0;
 const rem=i=>h[i]-low[i]+1n, min=(a,b)=>a<b?a:b;
 const ord=(A)=>A.slice().sort((i,j)=>rank([j,h[j]],[i,h[i]]));
 function emit(w,r=1n){if(r<1n)throw Error('empty');out.push([w,r]);for(let i of w)h[i]-=r;last=w.at(-1);}
 while(true){
  let A=h.map((_,i)=>i).filter(i=>rem(i)>0n&&!P.some((row,j)=>row[i]&&rem(j)>0n));
  if(!A.length)break;if(A.length===1){emit(A,rem(A[0]));continue;}
  let ended=false;
  if(last!==-1){
    const T=ord(A), j=T.find(i=>i!==last&&!P[last][i])??T[0];
    emit([j]);if(rem(j)===0n)continue;
  }
  function one(){let i=ord(A).find(i=>i!==last);emit([i]);if(rem(i)===0n)ended=true;}
  while(!ended){
   if(++iterations>20*q*q+10)throw Error('iteration budget');
   let t=ord(A), i=t[0], H=h[i], T=t.filter(j=>h[j]===H);
   if(T.length>=2){
    let m=T.length,R=T.reduce((r,j)=>min(r,rem(j)-1n),N),w=T.slice();
    if(t[m]!==undefined)R=min(R,H-h[t[m]]);
    if(last===w[0]){[w[0],w[1]]=[w[1],w[0]];if(m>=3)R=min(R,1n);}
    if(!R){for(let j=0;j<m&&!ended;j++)one();if(!ended)throw Error('expected exhaustion');}
    else emit(w,R);
   }else{
    if(last===i){one();continue;}
    let S=h[t[1]], G=H-S,U=t.slice(1).filter(j=>h[j]===S),m=U.length,M=BigInt(m);
    if(G<=M){
     for(let z=0;z<m&&!ended;z++){one();if(ended||h[i]===S)break;one();}
     if(!ended&&h[i]!==S)throw Error('expected catch');
     continue;
    }
    let R=U.reduce((r,j)=>min(r,rem(j)-1n),(rem(i)-1n)/M);
    if(t[m+1]!==undefined)R=min(R,S-h[t[m+1]]);
    if(m>1)R=min(R,(G-M-1n)/(M-1n)+1n);
    if(!R){for(let z=0;z<2*m&&!ended;z++)one();if(!ended)throw Error('expected exhaustion after alternating');}
    else emit(U.flatMap(j=>[i,j]),R);
   }
  }
 }
 return [out,iterations];
}
function make(q,rand){let P=Array.from({length:q},(_,i)=>Array.from({length:q},(_,j)=>i<j&&!!rand(2)));for(let k=0;k<q;k++)for(let i=0;i<q;i++)for(let j=0;j<q;j++)P[i][j] ||= P[i][k]&&P[k][j];return P;}
function score(P,L,W){
 const n=L.reduce((a,b)=>a+b,0n),r=L.map(()=>0n), C=(i,j)=>i===j||P[i][j];
 let b=0n,last=-1;
 for(const [w,e] of W){
  for(let z=0;z<w.length;z++){
   let i=w[z];
   if(P.some((row,j)=>row[i]&&r[j]!==L[j]))throw Error('illegal first');
   if(z&&C(w[z-1],i))b+=e;
  }
  if(e>1n)for(let i of w)if(w.some(j=>P[i][j]))throw Error('illegal repeat');
  if(last!==-1&&C(last,w[0]))b++;
  if(C(w.at(-1),w[0]))b+=e-1n;
  for(let j of w)r[j]+=e;
  last=w.at(-1);
 }
 if(r.some((v,i)=>v!==L[i]))throw Error('bad counts');
 return n-1n-b;
}
function brute(P,L){
 const type=L.flatMap((n,i)=>Array(Number(n)).fill(i)), n=type.length, U=(1<<n)-1;
 const pre=type.map((v,i)=>type.reduce((s,w,j)=>s|((P[w][v]||w===v&&j<i)?1<<j:0),0));
 const D=Array.from({length:U+1},()=>Array(n).fill(-1e5));
 for(let m=0;m<U;m++)for(let j=0;j<n;j++)if(!(m>>j&1)&&(m&pre[j])===pre[j]){
  const row=D[m|1<<j]; if(!m)row[j]=0;
  else for(let i=0;i<n;i++)if(m>>i&1)row[j]=Math.max(row[j],D[m][i]+Number(!(pre[j]>>i&1)));
 }
 return BigInt(Math.max(...D[U]));
}
function cut(P,L){
 let q=P.length,N=L.reduce((a,b)=>a+b),best=1n;
 for(let m=0;m<1<<q;m++){
  let rem=m,z=0n;
  for(let i=0;i<q;i++)if(!(m>>i&1))z-=L[i];
  while(rem){let i=31-Math.clz32(rem&-rem);rem^=1<<i;let c=[i];
    for(let j=0;j<c.length;j++)for(let k=0;k<q;k++)if(rem>>k&1&&!P[c[j]][k]&&!P[k][c[j]]){rem^=1<<k;c.push(k);}
    z+=c.length===1?L[i]:1n;
  }
  if(z>best)best=z;
 }
 return N-best;
}

function interpolate(P,L,low,hi,T){
 const q=L.length, J=(i,j)=>BigInt(i>=0&&j>=0&&i!==j&&!P[i][j]&&!P[j][i]);
 const add=(x,y)=>x.map((a,i)=>a+y[i]), minus=(x,y)=>x.map((a,i)=>a-y[i]), scale=(x,k)=>x.map(y=>y*k);
 const dims=w=>{const a=Array(q).fill(0n);for(let i of w)a[i]++;return a;};
 const sum=a=>a.reduce((s,v)=>s+v,0n);
 const ml=(a,b)=>a<b?a:b;
 const ml0=a=>a>0n?a:0n;
 function suffix(rem){return low.filter(i=>rem[i]>0n).map(i=>[i,rem[i]]);}
 function scoreTail(previous,vec){
   let z=0n;
   for(const [i,c] of vec)if(c>0n){z+=J(previous,i);previous=i;}
   return z;
 }
 function clean(vec){
   const z=[];
   for(const [i,c] of vec)if(c>0n){
     if(z.length&&z.at(-1)[0]===i)z.at(-1)[1]+=c;else z.push([i,c]);
   }
   return z;
 }
 function slice(vec,l,r){
   const z=[];let x=0n;
   for(const [i,c] of vec){
     const v=x+c;
     const h=ml(v,r)- (x>l?x:l);
     if(h>0n)z.push([i,h]);
     if(v>=r)break;
     x=v;
   }
   return z;
 }
 function insert(vec,at,i){const n=sum(vec.map(x=>x[1]));return clean([...slice(vec,0n,at),[i,1n],...slice(vec,at,n)]);}
 function omit(vec,at){const n=sum(vec.map(x=>x[1]));return clean([...slice(vec,0n,at),...slice(vec,at+1n,n)]);}
 function at(vec,k){
   if(k<0n)return -1;
   for(const [i,c] of vec){if(k<c)return i;k-=c;}
   return -1;
 }
 let prefix=[],rem=L.slice(),p=-1,F=0n;
 const out=vec=>[...prefix,...vec.filter(x=>x[1]>0n).map(([i,c])=>[[i],c])];
 if(scoreTail(-1,suffix(rem))===T)return {W:out(suffix(rem)),replay:0,repair:0};
 function emit(w,e){
   if(!w.length||e===0n)return;
   let curr=0n;for(let i=1;i<w.length;i++)curr+=J(w[i-1],w[i]);
   F+=J(p,w[0])+e*curr+(e-1n)*J(w.at(-1),w[0]);
   prefix.push([w,e]);p=w.at(-1);rem=minus(rem,scale(dims(w),e));
 }
 function replay(x,tail){
   let loc=0n, atBlock=-1;
   for(let k=0;k<tail.length;k++){if(tail[k][0]===x){atBlock=k;break;}loc+=tail[k][1];}
   if(atBlock<0)throw Error('missing pulled type');
   const before=omit(tail,loc);
   let pos=loc, events=0, prior=tail;
   if(F+scoreTail(p,prior)>=T)throw Error('pull before had already hit');
   for(let k=atBlock-1;k>=0;k--){
     const [i,len]=tail[k];
     if(!J(i,x))throw Error('invalid pull across comparable');
     const to=pos-len;
     for(let cand of len>1n?[pos-1n,to]:[to]){
       const current=insert(before,cand,x), now=F+scoreTail(p,current);events++;
       if(now===T)return {W:out(current),replay:events,repair:0};
       if(now>T){
         if(now!==T+1n||F+scoreTail(p,prior)!==T-1n)throw Error('bad score jump');
         if(len>2n&&cand===to)prior=insert(before,to+1n,x);
         return repair(prior,cand,events);
       }
       prior=current;
     }
     pos=to;
   }
   throw Error('a pull crossing never found');
 }
 function repair(vec,start,events){
   let passes=0, repairs=[]
   while(true){
     if(++passes>q+2)throw Error('too many repair steps');
     const a=at(vec,start),b=at(vec,start+1n), left=start===0n?p:at(vec,start-1n), next=at(vec,start+2n);
     if(left<0||next<0||!J(a,b)||!J(left,b)||!J(a,next)||J(left,a)||J(b,next))throw Error('bad repair four-point pattern');
     const n=sum(vec.map(x=>x[1]));
     const tail=slice(vec,start+1n,n);
     let v=b,end=start,scan=0;
     for(const [i,c] of tail){
       if(!J(a,i)||J(v,i))break;
       end+=c;v=i;scan++;
     }
     if(end<start+2n)throw Error('repair did not span at least two');
     const out0=omit(vec,start), now=insert(out0,end,a);
     const sc=F+scoreTail(p,now);repairs.push(scan);
     if(sc===T)return {W:out(now),replay:events,repair:passes};
     if(sc!==T-1n)throw Error('wrong score on repair');
     vec=now;start=end-1n;
   }
 }
 for(const [w,E] of hi){
   const len=w.length,W=dims(w),Pfx=[Array(q).fill(0n)],G=[0n];
   for(let j=0;j<len;j++){
      Pfx.push(add(Pfx.at(-1),dims([w[j]])));
      G.push(G.at(-1)+(j?J(w[j-1],w[j]):0n));
   }
   const d=G.at(-1)+J(w.at(-1),w[0]), bridge=J(p,w[0]);
   const val=(k,s)=>{
     const r=minus(minus(rem,scale(W,k)),Pfx[s]);
     return F+bridge+k*d+G[s]+scoreTail(w[s-1],suffix(r));
   };
   let K=null,S=null,when=null;
   function maybe(k,s){
      const z=k*BigInt(len)+BigInt(s);
      if(when===null||z<when){when=z;K=k;S=s;}
   }
   if(E>1n)for(let s=1;s<=len;s++){
     let z=val(0n,s), k;
     if(z>=T)k=0n;
     else if(d)k=(T-z+d-1n)/d;
     else continue;
     if(k<E-1n)maybe(k,s);
   }
   if(when===null)for(let s=1;s<=len;s++)if(val(E-1n,s)>=T){
     maybe(E-1n,s);break;
   }
   if(when!==null){
     const direct=val(K,S);
     emit(w,K);
     if(direct===T){
       emit(w.slice(0,S),1n);
       if(F+scoreTail(p,suffix(rem))!==T)throw Error('direct replay mismatch');
       return {W:out(suffix(rem)),replay:0,repair:0};
     }
     emit(w.slice(0,S-1),1n);
     return replay(w[S-1],suffix(rem));
   }
   emit(w,E);
 }
 throw Error('no interpolation found');
}
let seed=1808338943;
function rnd(n){return (seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n;}
let qsmall=0,qhuge=0,queries=0,swaps=0,repair=0,maxrepair=0;
for(let t=0;t<1800;t++){
 const small=t<1450,q=1+rnd(8),P=make(q,n=>rnd(n));
 const L=Array.from({length:q},()=>small?BigInt(1+rnd(13)):BigInt(1+rnd(91))*10n**BigInt(rnd(104))+1n);
 const low=P.map((_,i)=>i);
 const j=(a,b)=>BigInt(!P[a][b]), min=low.slice(1).reduce((s,b,i)=>s+j(low[i],b),0n);
 const [hi]=batched(P,L),max=score(P,L,hi);
 let choices=[min,max];
 for(let k=0;k<6;k++)choices.push(min+(max-min)*BigInt(rnd(100000))/99999n);
 for(const goal of choices){
   const r=interpolate(P,L,low,hi,goal);
   if(score(P,L,r.W)!==goal)throw Error('wrong target '+goal);
   queries++;swaps+=r.replay;repair+=r.repair;maxrepair=Math.max(maxrepair,r.repair);
 }
 if(small)qsmall++;else qhuge++;
}
console.log({qsmall,qhuge,queries,swaps,repair,maxrepair});
