const printResult = value => console.log(JSON.stringify(value));

function run(m,limit,R) {
 let lab=Array.from({length:m},()=>new Int16Array(m));
 const B=[],D=new Int8Array(m),P=[],T=[];
 for(let a=0;a<m;a++)for(let b=a+1;b<m;b++){P.push([a,b]);for(let c=b+1;c<m;c++)T.push([a,b,c]);}
 let cnt=0,W=null,abort=false;
 function add(X){
  if(X.some(a=>D[a]===3))return false;
  const z=B.length+1;
  for(let i=0;i<X.length;i++)for(let j=i+1;j<X.length;j++){
   let a=X[i],b=X[j];
   if(lab[a][b])return false;
   for(let c=0;c<m;c++){
    if(c===a||c===b||!lab[a][c])continue;
    for(let d=0;d<m;d++){
     if(d===a||d===b||d===c)continue;
     let q=lab[a][c],r=lab[c][d],s=lab[d][b];
     if(q&&r&&s&&q!==r&&q!==s&&r!==s)return false;
    }
   }
  }
  B.push(X);for(let a of X)D[a]++;
  for(let a of X)for(let b of X)if(a!==b)lab[a][b]=z;
  return true;
 }
 function undo(X){B.pop();for(let a of X)D[a]--;for(let a of X)for(let b of X)if(a!==b)lab[a][b]=0;}
 function dfs(t,p,startT,startP){
  if(++cnt===limit){abort=true;return true;}
  if(!t&&!p){W=B.slice();return true;}
  for(let i=0;i<m;i++)if(3-D[i]>t+p)return false;
  let Q=t?T:P,K=t?startT:startP;
  // Sorted within each size; saturated point feasibility applies globally.
  for(let i=K;i<Q.length;i++){
   let X=Q[i];if(!add(X))continue;
   if(dfs(t? t-1:0,t?p:p-1,t?i+1:startT,t?startP:i+1))return true;
   undo(X);
  }
  return false;
 }
 for(const X of R)if(!add(X))throw R;dfs(m-2,0,0,0);return {m,R,cnt,abort,W};
}
let roots=[[[0,1],[2,3],[4,5]],[[0,1],[1,2],[3,4]],[[0,1],[1,2],[2,3]],[[0,1],[0,2],[0,3]],[[0,1],[1,2],[0,2]]];for(let m=6;m<=11;m++){let total=0;for(let R of roots){let Q=run(m,15000000,R);total+=Q.cnt;if(Q.W||Q.abort)throw Q;}printResult({m,total,done:true});}