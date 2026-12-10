
function vec(i){return [0,Math.floor(i/3),i%3]}
function cert(res, grp){
 let n=grp.reduce((a,b)=>a+b[1],0), a=res.reduce((a,b)=>a+b,0);
 let q=(a+n-1)/3, L=Array.from({length:9},(_,i)=>q-Math.floor(i/3)),U=Array.from({length:9},(_,i)=>q+1+Math.floor(i/3));
 // After constant quotient removal, candidate total dimension is a+n.
 let z=Array.from({length:3},()=>[0,0,0]);for(let [i,x] of grp){let v=vec(i);v.forEach((c,k)=>z[k][c]+=x);}
 let slots=res.map((r,i)=>[r,vec(i)]).filter(x=>x[0]);
 const moves=slots.map(([r,v])=>[0,1,2].map(p=>[0,1,2].flatMap(row=>Array.from({length:r},(_,k)=>3*row+(p+k+3-v[row])%3))));
 let b=Math.floor(n/3),rr=n%3;
 for(let p=0;p<3;p++){let H=[0,1,2].map(c=>b+(Number((c-p+3)%3<rr))), lo=[],hi=[];
  for(let row=0;row<3;row++)for(let c=0;c<3;c++){let F=z[row].map((e,s)=>[e,H[(s+c)%3]]);lo.push(Math.max(0,...F.map(([x,y])=>x+y-n)));hi.push(F.reduce((v,[x,y])=>v+Math.min(x,y),0));}
  function rec(j){
   if(j===slots.length)return lo.every((x,i)=>x>=L[i]);
   for(let vs of moves[j]){for(let k of vs)lo[k]++,hi[k]++;
     let pass=hi.every((x,i)=>x<=U[i])&&rec(j+1);
     for(let k of vs)lo[k]--,hi[k]--;
     if(pass)return true;
   }
   return false;
  }
  if(hi.every((x,i)=>x<=U[i])&&rec(0))return true;
 }
 return false;
}

const H=(m,p)=>[0,1,2].map(c=>Math.floor(m/3)+Number((c-p+3)%3<m%3));
function* words(h, w=[]){
 if(!h.some(Boolean)){yield w;return}
 for(let c=0;c<3;c++)if(h[c]){const u=h.slice();u[c]--;yield* words(u,[...w,c]);}
}
function checkDouble(){
 let R=[0,2,0,2,0,0,0,0,2],g=[[0,4],[2,6]],rows=0,passes=0,max=0;
 for(let r=0;r<27;r++)for(let p=0;p<9;p++){
  let fixed=[1,3,8].flatMap((i,j)=>H(2,Math.floor(r/3**j)%3).flatMap((z,c)=>Array(z).fill([i,c])));
  let success=0;
  for(let a of words(H(2,p%3)))for(let b of words(H(2,Math.floor(p/3)))){
    let pairs=fixed.concat(g[0].map((i,j)=>[i,a[j]]),g[1].map((i,j)=>[i,b[j]]));
    let h=Array(9).fill(0);for(let [i,x] of pairs)vec(i).forEach((s,j)=>h[3*j+(x+3-s)%3]++);
    if(h.every((v,i)=>v>=3-Math.floor(i/3)&&v<=4+Math.floor(i/3)))success++;
  }
  max=Math.max(max,success);rows++;passes+=Number(success===4);
 }
 if(rows!==243||passes!==0)throw Error('double witness');
 return [rows,passes,max];
}

function exactLocal(){
  let count=0;
  for(let k=1;k<=4;k++)for(let a=0;a<9;a++)for(let b=0;b<9;b++)if(a!==b)for(let p=0;p<3;p++){
    const h=H(k+1,p), labels=[a,...Array(k).fill(b)], z=Array.from({length:3},()=>[0,0,0]);
    for(let i of labels)vec(i).forEach((c,j)=>z[j][c]++);
    const lo=Array(9).fill(Infinity),hi=Array(9).fill(-Infinity);
    for(let w of words(h)){
      const cnt=Array(9).fill(0);
      labels.forEach((i,j)=>vec(i).forEach((c,r)=>cnt[3*r+(w[j]+3-c)%3]++));
      cnt.forEach((v,j)=>{lo[j]=Math.min(lo[j],v);hi[j]=Math.max(hi[j],v)});
    }
    for(let r=0;r<3;r++)for(let c=0;c<3;c++){
      const F=z[r].map((e,s)=>[e,h[(s+c)%3]]);
      if(lo[3*r+c]!==Math.max(0,...F.map(([x,y])=>x+y-k-1))||hi[3*r+c]!==F.reduce((v,[x,y])=>v+Math.min(x,y),0))throw Error('local intervals');
      count++;
    }
  }
  return count;
}
function run(k){
 const need=(1-((k+1)%3)+3)%3;
 let total=0;
 for(let a=0;a<9;a++)for(let b=0;b<9;b++)if(a!==b&&(k!==1||a<b)){
  const ix=[];for(let i=0;i<9;i++)if(i!==a&&i!==b)ix.push(i);
  for(let w=0;w<3**7;w++){
   const res=Array(9).fill(0);ix.forEach((i,j)=>res[i]=Math.floor(w/3**j)%3);
   if(res.reduce((x,y)=>x+y,0)%3!==need)continue;
   total++;
   if(!cert(res,[[a,1],[b,k]]))throw Error('residue: '+[k,a,b,w]);
  }
 }
 if(total!==(k===1?26244:52488))throw Error('roster');
 return total;
}
console.log('literal local row/color extrema',exactLocal());
console.log('partner seeds', [1,2,3,4].map(run).join(' '));
console.log('two-merger obstruction: phases, robust phases, best accepted words',checkDouble().join(' '));
