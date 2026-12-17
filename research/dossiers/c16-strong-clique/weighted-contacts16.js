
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
 if(d.length<8)return false;
 const best=d.slice(0,8);
 for(const p of orders(8,8)){
  if(p[0]!==0||p[1]>p[7])continue;
  if(enough(p.map((x,i)=>15-best[x]-best[p[(i+1)%8]])))return true;
 }
 return false;
}
function weightOptions(w){
 const q=w.length, total=(1<<q)-1, gains=Array.from({length:q},()=>Array(q).fill(0)), odds=Array.from({length:q},()=>Array(q).fill(0));
 for(let i=0;i<q;i++){
  const seen=new Set();
  function visit(j,S,length){
   if(length>=2&&length%2===0)gains[i][j]|=1<<(7-length/2);
   if(length%2===1)odds[i][j]|=1<<((15-length)/2);
   if(length===12)return;
   const key=(S*q+j)*13+length;
   if(seen.has(key))return;
   seen.add(key);
   for(const t of indexes(total&~S)){
    const next=length+1+((w[j]>>t)&1);
    if(next<=12)visit(t,S|(1<<t),next);
   }
  }
  visit(i,1<<i,0);
 }
 return {gains,odds};
}
function rowRelations(d){
 const l=d.length;
 const rows=Array.from({length:7},()=>Array(l).fill(0));
 for(let i=0;i<l;i++)rows[1][i]=1<<i;
 for(let s=2;s<=6&&s<=l;s++)for(const p of orders(l,s)){
  if(p[0]>p[s-1])continue;
  const avail=p.slice(1).map((x,i)=>13-d[p[i]]-d[x]);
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
   if(!left.every(x=>x<=15-q))return false;
   const rowMask=Array(l).fill(0);
   for(let i=0;i<q;i++)for(const x of indexes(answer[i]))rowMask[x]|=1<<i;

   function size(x,y,i=-1,j=-1){
     let cols=rowMask[x]&rowMask[y];
     if(i>=0)cols &= ~((1<<i)|(1<<j));
     return bitCount(cols)+Math.max(0,15-q-left[x]-left[y]);
   }
   if(l>=8){
     for(const p of orders(l,8)){
       if(p[0]!==Math.min(...p)||p[1]>p[7])continue;
       if(enough(p.map((x,k)=>size(x,p[(k+1)%8]))))return false;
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
      return heavy+Math.max(0,15-q-left[x]-left[y]);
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
  const next=unused^(1<<j), maxLeft=bitCount(next)+15-q;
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
 for(let x=lo;x<=15&&(l-p.length)*x<=total;x++)yield*deficits(l,total-x,p.concat(x),x);
}
