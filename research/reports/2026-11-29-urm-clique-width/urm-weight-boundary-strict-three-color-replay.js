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

  let strict=0, fallbacks=0;
  for(const sizes of [[1,1,1],[1,1,2],[1,2,2],[2,2,2]]) {
    const bits=sizes[0]*sizes[1]+sizes[0]*sizes[2]+sizes[1]*sizes[2];
    for(let mask=0;mask<(1<<bits);mask++){
      let n=0; for(let m=mask;m;m&=m-1)n++;
      if(n>4)continue;
      for(const fallback of [false,true]){
        const f=fixture(sizes,mask,fallback);
        if(f.A.length>11)continue;
        const expected=cliques(f)+Number(fallback), q=brute(f,1,4);
        if(expected>0 ? q.max!==4*f.T||q.ways!==expected : q.max>=4*f.T)
          throw Error("three-color strict optimum");
        strict++;fallbacks+=Number(fallback);
      }
    }
  }
  return {strict,fallbacks};

}

console.log(replay());
