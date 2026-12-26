"use strict";

function replay() {
  function fixture(sizes, mask, fallback=false) {
    let bit=0;
    const edges=[];
    for(let i=0;i<sizes.length;i++)for(let j=i+1;j<sizes.length;j++){
      const B=[];
      for(let x=0;x<sizes[i];x++)for(let y=0;y<sizes[j];y++){
        if(mask&(1<<bit))B.push([x,y]);
        bit++;
      }
      edges.push({i,j,B});
    }
    let T=0;
    const L=[],R=[],hi=[];
    function add(type,indices){
      const ids=[];
      for(const [x,y] of indices){
        const id=L.length;
        L.push({type,index:x});R.push({type,index:y});ids.push(id);
      }
      hi[type]=ids;
    }
    for(let i=0;i<sizes.length;i++)add(T++,Array.from({length:sizes[i]},(_,x)=>[x,x]));
    const unequal=[],complete=[];
    for(const {i,j,B} of edges){
      const t=T++;
      add(t,B);
      complete.push([i,t],[t,j]);
      unequal.push([t,i],[j,t]);
    }
    const old=L.length;
    if(fallback){
      for(let t=0;t<T;t++){L.push({type:T,index:t}); R.push({type:T,index:t});}
    }
    const n=L.length, A=Array.from({length:n},()=>Array(n).fill(-1));
    for(let u=0;u<n;u++)for(let v=0;v<n;v++){
      const x=L[u],y=R[v];
      if(u===v){A[u][v]=1;continue;}
      if(u>=old || v>=old){
        if((u>=old)!==(v>=old))A[u][v]=0;
      }else if(x.type===y.type||complete.some(([a,b])=>x.type===a&&y.type===b)||
          unequal.some(([a,b])=>x.type===a&&y.type===b&&x.index!==y.index))A[u][v]=0;
    }
    return {sizes,edges,T,L,R,A,hi,unequal,complete,old,fallback};
  }
  function cliques({sizes,edges}){
   let total=0;
   function go(S){
     if(S.length===sizes.length){total++;return;}
     for(let v=0;v<sizes[S.length];v++){
       if(edges.some(({i,j,B})=>j===S.length&&!B.some(([x,y])=>x===S[i]&&y===v)))continue;
       go([...S,v]);
     }
   }
   go([]);return total;
  }
  function urm(A, M){
   const state=Array(M.length).fill(0);
   function visit(i){
     if(state[i])return state[i]===2;
     state[i]=1;
     for(let j=0;j<M.length;j++)if(i!==j&&A[M[i][0]][M[j][1]]>=0&&!visit(j))return false;
     state[i]=2;
     return true;
   }
   return M.every((_,i)=>visit(i));
  }
  function expression(F){
   const {L,R,old,unequal,complete,A,T}=F;
   const n=L.length, B=Array.from({length:n},()=>Array(n).fill(false));
   // The unweighted new/past labels of a slot are represented by batch membership.
   const batches=Math.max(0,...L.slice(0,old).map(u=>u.index+1),...R.slice(0,old).map(v=>v.index+1));
   for(let b=0;b<batches;b++)for(const [a,c] of unequal){
     for(let u=0;u<old;u++)if(L[u].type===a)for(let v=0;v<old;v++)if(R[v].type===c){
       if((L[u].index===b&&R[v].index<b)||(R[v].index===b&&L[u].index<b))B[u][v]=true;
     }
   }
   for(let u=0;u<old;u++)for(let v=0;v<old;v++){
     if(L[u].type===R[v].type||complete.some(([a,b])=>L[u].type===a&&R[v].type===b))B[u][v]=true;
   }
   if(F.fallback){
     for(let b=0;b<T;b++)B[old+b][old+b]=true;
     for(let u=0;u<old;u++)for(let v=old;v<n;v++)B[u][v]=B[v][u]=true;
   }
   for(let u=0;u<n;u++)for(let v=0;v<n;v++)if(B[u][v]!==(A[u][v]>=0))throw Error("expression");
  }
  function checkCeiling(F){
   const {T,A,hi,old}=F,n=A.length;
   let count=0,extra=0,duplicates=0,tries=0;
   expression(F);
   for(let u=0;u<n;u++)for(let v=0;v<n;v++)if((A[u][v]===1)!==(u===v))throw Error("high edges are not a matching");
   function purity(M){
     for(let u=0;u<n;u++)if(M.every(([a])=>a!==u))
       for(let v=0;v<n;v++)if(A[u][v]===0&&M.every(([,b])=>b!==v)){
         if(urm(A,[...M,[u,v]]))throw Error("low edge at ceiling");
         const sameLeft=M.some(([a])=>F.L[u].type===F.L[a].type&&F.L[u].index===F.L[a].index);
         const sameRight=M.some(([,b])=>F.R[v].type===F.R[b].type&&F.R[v].index===F.R[b].index);
         if(sameLeft||sameRight)duplicates++;
         extra++;
       }
   }
   function go(M){
     if(M.length===T){
       tries++;
       if(!urm(A,M))return;
       count++;purity(M);return;
     }
     for(const u of hi[M.length])go([...M,[u,u]]);
   }
   go([]);
   if(count!==cliques(F))throw Error("not parsimonious");
   if(F.fallback){
     const all=Array.from({length:T},(_,u)=>[old+u,old+u]);
     if(!urm(A,all))throw Error("fallback");
     purity(all);
     for(let u=0;u<old;u++)for(let v=old;v<n;v++)if(urm(A,[[u,u],[v,v]]))throw Error("modes mix");
   }
   return {count,extra,duplicates,tries};
  }
  function brute(F,low,high){
   const {A}=F,n=A.length;
   let max=-1,ways=0;
   function walk(u,used,score,M){
     if(u===n){
       if(score>max){max=score;ways=0;}
       if(score===max)ways++;
       return;
     }
     walk(u+1,used,score,M);
     for(let v=0;v<n;v++)if(!(used&(1<<v))&&A[u][v]>=0){
       const Q=[...M,[u,v]];
       if(urm(A,Q))walk(u+1,used|(1<<v),score+(A[u][v]?high:low),Q);
     }
   }
   walk(0,0,0,[]);return {max,ways};
  }
  let positive=0,checked=0,extra=0,dups=0,tries=0,bruteChecks=0;
  for(let mask=0;mask<4096;mask++){
   const f=fixture([2,2,2],mask,false),q=checkCeiling(f);
   if(q.count)positive++;
   extra+=q.extra;dups+=q.duplicates;tries+=q.tries;checked++;
   if(mask%17===0){const r=checkCeiling(fixture([2,2,2],mask,true));extra+=r.extra;dups+=r.duplicates;tries+=r.tries;}
  }
  for(const sizes of [[1,1],[2,1],[2,2]])for(let mask=0;mask<(1<<(sizes[0]*sizes[1]));mask++){
   for(const fallback of [false,true]){
     const f=fixture(sizes,mask,fallback);
     if(f.A.length>10)continue;
     for(const [low,high] of [[0,1],[1,4]]){
       const expected=cliques(f)+Number(fallback), q=brute(f,low,high);
       if(expected>0 ? q.max!==high*f.T||q.ways!==expected : q.max>=high*f.T)throw Error("full optimum");
       bruteChecks++;
     }
   }
  }
  return {checked,positive,tries,extra,duplicatesTested:dups,bruteChecks};
}

console.log(replay());
