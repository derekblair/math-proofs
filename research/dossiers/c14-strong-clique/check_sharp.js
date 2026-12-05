"use strict";
function check() {

function bits(m){const out=[];while(m){const b=m&-m;m^=b;out.push(31-Math.clz32(b));}return out;}
function pop(m){let c=0;while(m){m&=m-1;c++;}return c;}
const mix=x=>Math.imul(x^(x>>>16),1103515245)^Math.imul(x^(x>>>11),2654435761);
function colors(a){
 let c=a.map(pop);
 for(let t=0;t<3;t++){
  const h=c.map(mix);
  c=a.map((m,i)=>{let s=0,x=0;while(m){const b=m&-m;m^=b;const y=h[31-Math.clz32(b)];s=(s+y)|0;x^=y;}return mix(h[i]+Math.imul(s,2731)+Math.imul(x,8089));});
 }
 return c;
}
function isomorphic(a,b,c,d){
 const n=a.length, map=new Int8Array(n), opts=c.map(x=>d.reduce((m,y,i)=>x===y?m|(1<<i):m,0));
 if(opts.some(m=>!m))return false;
 const order=opts.map((m,i)=>i).sort((i,j)=>pop(opts[i])-pop(opts[j]));
 function visit(depth,used){
  if(depth===n)return true;
  const i=order[depth];let m=opts[i]&~used;
  candidate: while(m){
   const p=m&-m;m^=p;const j=31-Math.clz32(p);
   for(let h=0;h<depth;h++){const x=order[h],y=map[x];if(((a[i]>>x)&1)!==((b[j]>>y)&1))continue candidate;}
   map[i]=j;
   if(visit(depth+1,used|p))return true;
  }
  return false;
 }
 return visit(0,0);
}
function insert(d,a){
 const c=colors(a), k=c.slice().sort((x,y)=>x-y).join(",");
 let V=d.get(k);if(!V){V=[];d.set(k,V);}
 if(V.some(({a:b,c:h})=>isomorphic(a,b,c,h)))return;
 V.push({a,c});
}
function cycleAtLast(a,target){
 const n=a.length, root=n-1, all=(1<<n)-1;
 if(n*2<target)return false;
 const cache=new Set();
 function visit(x,seen,progress){
  const closing=1+((a[x]>>root)&1);
  if(progress+closing===target&&pop(seen)>=3)return true;
  if(progress+closing>=target+1 || progress+2*(n-pop(seen)+1)<target)return false;
  const key=(seen*n+x)*target+(progress-1);
  if(cache.has(key))return false;
  let m=all&~seen;
  while(m){
   const b=m&-m;m^=b;const y=31-Math.clz32(b),addition=1+((a[x]>>y)&1);
   if(progress+addition<target&&visit(y,seen|b,progress+addition))return true;
  }
  cache.add(key);return false;
 }
 for(let x=0;x<root;x++)if(visit(x,(1<<root)|(1<<x),1+((a[root]>>x)&1)))return true;
 return false;
}
function extend(old,target){
 const next=new Map(), raw=new Set();
 for(const a of old){
  const n=a.length, deck=[...a,0];
  for(let links=0;links<(1<<n);links++){
   for(let i=0;i<n;i++)deck[i]=a[i]|(((links>>i)&1)<<n);
   deck[n]=links;const key=String.fromCharCode(...deck);
   if(raw.has(key))continue;raw.add(key);
   if(!cycleAtLast(deck,target))insert(next,deck.slice());
  }
 }
 return [...next.values()].flat().map(x=>x.a);
}


function bitCount(x){let n=0;while(x){x&=x-1;n++;}return n;}
function* indexes(x){while(x){const b=x&-x;x^=b;yield 31-Math.clz32(b);}}
function* orders(l,size){
 const seq=[];
 function* add(used){
  if(seq.length===size){yield seq.slice();return;}
  for(let i=0;i<l;i++)if(!(used&(1<<i))){seq.push(i);yield*add(used|(1<<i));seq.pop();}
 }
 yield*add(0);
}
function enough(sizes){return sizes.sort((a,b)=>a-b).every((x,i)=>x>=i+1);}
function pureCycle(d){
 if(d.length<7)return false;
 const best=d.slice(0,7);
 for(const p of orders(7,7)){
  if(p[0]!==0||p[1]>p[6])continue;
  if(enough(p.map((x,i)=>13-best[x]-best[p[(i+1)%7]])))return true;
 }
 return false;
}
function weightOptions(w){
 const q=w.length, total=(1<<q)-1, gains=Array.from({length:q},()=>Array(q).fill(0)), odds=Array.from({length:q},()=>Array(q).fill(0));
 for(let i=0;i<q;i++){
  const seen=new Set();
  function visit(j,S,length){
   if(length>=2&&length%2===0)gains[i][j]|=1<<(6-length/2);
   if(length%2===1)odds[i][j]|=1<<((13-length)/2);
   if(length===10)return;
   const key=(S*q+j)*11+length;
   if(seen.has(key))return;
   seen.add(key);
   for(const t of indexes(total&~S)){
    const next=length+1+((w[j]>>t)&1);
    if(next<=10)visit(t,S|(1<<t),next);
   }
  }
  visit(i,1<<i,0);
 }
 return {gains,odds};
}
function rowRelations(d){
 const l=d.length;
 const rows=Array.from({length:6},()=>Array(l).fill(0));
 for(let i=0;i<l;i++)rows[1][i]=1<<i;
 for(let s=2;s<=5&&s<=l;s++)for(const p of orders(l,s)){
  if(p[0]>p[s-1])continue;
  const avail=p.slice(1).map((x,i)=>11-d[p[i]]-d[x]);
  if(enough(avail)){rows[s][p[0]]|=1<<p[s-1];rows[s][p[s-1]]|=1<<p[0];}
 }
 return rows;
}
function possible(weights,d,edgeAllowance){
 const {gains,odds}=weights;
 const q=gains.length,l=d.length,full=(1<<l)-1, layers=rowRelations(d);
 const forces=Array.from({length:q},()=>Array(q));
 const possibleMasks=Array.from({length:1<<l},(_,i)=>i).sort((a,b)=>bitCount(b)-bitCount(a));
 for(let i=0;i<q;i++)for(let j=0;j<q;j++){
  const relate=Array(l).fill(0);
  for(const s of indexes(gains[i][j]))for(let x=0;x<l;x++)relate[x]|=layers[s][x];
  forces[i][j]=possibleMasks.reduce((acc,C)=>{acc[C]=0;for(const x of indexes(C))acc[C]|=relate[x];return acc;},[]);
 }
 const left=d.slice(), answer=Array(q).fill(0);
 let calls=0;
 function visit(unused,avail){
  calls++;
  
  if(!unused){
   if(!left.every(x=>x<=13-q))return false;
   const rowMask=Array(l).fill(0);
   for(let i=0;i<q;i++)for(const x of indexes(answer[i]))rowMask[x]|=1<<i;

   function size(x,y,i=-1,j=-1){
     let cols=rowMask[x]&rowMask[y];
     if(i>=0)cols &= ~((1<<i)|(1<<j));
     return bitCount(cols)+Math.max(0,13-q-left[x]-left[y]);
   }
   if(l>=7){
     for(const p of orders(l,7)){
       if(p[0]!==Math.min(...p)||p[1]>p[6])continue;
       if(enough(p.map((x,k)=>size(x,p[(k+1)%7]))))return false;
     }
   }
   const banned=Array(l).fill(0);let excluded=0;
   for(let i=0;i<q;i++)for(let j=i+1;j<q;j++){
    if(!answer[i]||!answer[j])continue;
    for(const s of indexes(gains[i][j]))for(const p of orders(l,s)){
     if(!(answer[i]&(1<<p[0]))||!(answer[j]&(1<<p[s-1])))continue;
     const sizes=p.slice(1).map((x,k)=>{
      const y=p[k];
      const heavy=bitCount(rowMask[x]&rowMask[y]&~((1<<i)|(1<<j)));
      return heavy+Math.max(0,13-q-left[x]-left[y]);
     });
     if(enough(sizes))return false;
    }

    for(const s of indexes(odds[i][j]))for(const p of orders(l,s)){
     if(!(answer[i]&(1<<p[0]))||!(answer[j]&(1<<p[s-1])))continue;
     const sizes=p.slice(1).map((x,k)=>size(x,p[k],i,j));
     for(let k=0;k+1<p.length;k++){
      const x=p[k],y=p[k+1];
      if(banned[x]&(1<<y))continue;
      if(enough(sizes.filter((_,z)=>z!==k))){
       banned[x]|=1<<y;banned[y]|=1<<x;if(++excluded>edgeAllowance)return false;
      }
     }
    }
   }
   return true;
  }
  let forced=0;
  for(let i=0;i<l;i++)if(!left[i])forced|=1<<i;
  let j=-1,least=Infinity;
  for(const x of indexes(unused)){
   if((avail[x]&forced)!==forced)return false;
   const count=bitCount(avail[x]);
   if(count<least){least=count;j=x;}
  }
  const next=unused^(1<<j), maxLeft=bitCount(next)+13-q;
  for(const C of possibleMasks){
   if((C&~avail[j])||(C&forced)!==forced)continue;
   const absent=full^C;
   for(const x of indexes(absent))left[x]--;
   let ok=left.every(x=>x<=maxLeft);
   if(ok){
    const caps=avail.slice();
    for(const y of indexes(next))caps[y]&=~forces[j][y][C];
    answer[j]=C;
    ok=visit(next,caps);
   }
   for(const x of indexes(absent))left[x]++;
   if(ok)return true;
  }
  return false;
 }
 return {yes:visit((1<<q)-1,Array(q).fill(full)),answer,calls};
}
function* deficits(l,total,p=[],lo=0){
 if(p.length===l){yield p;return;}
 for(let x=lo;x<=13&&(l-p.length)*x<=total;x++)yield*deficits(l,total-x,p.concat(x),x);
}


function alphaByPath(a,target){
 const q=a.length, full=(1<<q)-1;
 if(2*(q-1)<target)return q;
 const N=Array(q).fill(0);
 for(let x=0;x<q;x++){
  const seen=new Set();
  function go(y,S,l){
   if(l===target){N[x]|=1<<y;return;}
   const key=(S*q+y)*target+l;
   if(seen.has(key))return;
   seen.add(key);
   let m=full&~S;
   while(m){
    const b=m&-m;m^=b;const z=31-Math.clz32(b),k=l+1+((a[y]>>z)&1);
    if(k<=target)go(z,S|b,k);
   }
  }
  go(x,1<<x,0);
 }
 let best=0;
 for(let m=1;m<=full;m++){
  const size=pop(m);if(size<=best)continue;
  let good=true,S=m;
  while(S){const b=S&-S;S^=b;const x=31-Math.clz32(b);if(N[x]&S){good=false;break;}}
  if(good)best=size;
 }
 return best;
}

const expected = [1,1,2,4,11,34,156,661,521,187,37,13,2,1];
let catalogue=[[]];
const stats=[];
for(let q=0;q<=13;q++){
 if(q===1)catalogue=[[0]];
 if(q>1)catalogue=extend(catalogue,14);
 if(catalogue.length!==expected[q])throw new Error("Wrong catalogue at "+q);
 if(q===13){
  if(catalogue.some(w=>w.some(Boolean)))throw new Error("Incomplete maximal core");
  continue;
 }
 const groups=[];
 for(const w of catalogue){
  const e=q*(q-1)/2-w.reduce((s,m)=>s+pop(m),0)/2;
  const alpha=alphaByPath(w,10);
  let need=0;
  for(let m=q;m<=13;m++)for(let a=0;a<=m-q;a++){
   const b=m-q-a,l=a+b,robust=q+b;
   const R=a*(3*m-q+1)-a*(a+1)/2+b*(2*m-q+10)-l*(l-1)/2;
   const raw=R-e-a*Math.max(0,robust-1);
   const target=13*34-78-q*34;
   if(raw-l*(q-alpha)<=target)continue;
   if(m!==13)throw new Error("Unexpected matching order");
   need=Math.max(need,raw-target);
  }
  if(need)groups.push({w,need});
 }
 let vectors=0,checks=0,calls=0;
 for(const group of groups){
  const pathWeights=weightOptions(group.w);
  for(const d of deficits(13-q,group.need-1)){
   vectors++;
   if(pureCycle(d))continue;
   checks++;
   const result=possible(pathWeights,d,group.need-1-d.reduce((s,x)=>s+x,0));
   calls+=result.calls;
   if(result.yes)throw new Error(JSON.stringify({q,group,d,mask:result.answer}));
  }
 }
 stats.push({q,weightedGraphs:catalogue.length,types:groups.length,vectors,checks,calls});
}
return stats;

}
const report=check();
const sums=(f)=>report.reduce((acc,row)=>acc+row[f],0);
if(sums("vectors")!==403469||sums("calls")!==2351935)throw Error(JSON.stringify(report));
console.log(JSON.stringify(report));
