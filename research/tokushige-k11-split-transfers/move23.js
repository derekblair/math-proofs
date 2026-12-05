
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

for (const [r,k] of [[2,2],[2,3],[2,4],[2,5],[2,6],[3,3],[3,4]]){
 const need=(1-((k+r)%3)+3)%3;
 let n=0,f=0,bad=new Set(),first=null;
 for(let a=0;a<9;a++)for(let b=0;b<9;b++)if(a!==b && Math.floor(a/3)===Math.floor(b/3)){
  for(let w=0;w<19683;w++){
   const res=Array.from({length:9},(_,i)=>Math.floor(w/3**i)%3);
   let s=res.reduce((x,y)=>x+y,0);if(s%3!==need)continue;
   n++;
   if(!cert(res,[[a,r],[b,k]])){f++;bad.add(s);first??=[a,b,res];}
  }
 }
 console.log(r,k,JSON.stringify({n,f,bad:[...bad].sort((a,b)=>a-b),first}));
}
