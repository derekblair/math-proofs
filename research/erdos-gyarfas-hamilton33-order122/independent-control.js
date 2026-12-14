const printResult=value=>console.log(JSON.stringify(value));
function scan(p){
 const N=33, blocked=new Uint8Array(N), used=new Uint8Array(N);
 const adj=Array.from({length:N},(_,i)=>[i-1,i+1].filter(j=>j>=0&&j<N));
 const M=new Int16Array(N);M.fill(-1);blocked[p]=1;
 let nodes=0,oracles=0,steps=0,cap=500000,stop=false,sol=null;
 function badChord(x,y){
  oracles++;
  const search=(v,d)=>{
    steps++;
    if(v===y)return d===3||d===7;
    if(d===7)return false;
    for(const w of adj[v])if(!used[w]){
      used[w]=1;const hit=search(w,d+1);used[w]=0;
      if(hit)return true;
    }
    return false;
  };
  used[x]=1;const result=search(x,0);used[x]=0;return result;
 }
 function dfs(){
  if(++nodes>cap){stop=true;return true;}
  let x=-1,candidates=[];
  for(let u=0;u<N;u++)if(!blocked[u]){
   const partners=[];
   for(let v=0;v<N;v++)if(!blocked[v]&&Math.abs(u-v)>1&&(u-v)%2!==0&&!badChord(u,v)) partners.push(v);
   if(!partners.length)return false;
   if(x===-1||partners.length<candidates.length){x=u;candidates=partners;}
   if(candidates.length===1)break;
  }
  if(x===-1){sol=Array.from(M);return true;}
  for(let y of candidates){
   blocked[x]=blocked[y]=1;M[x]=y;M[y]=x;adj[x].push(y);adj[y].push(x);
   if(dfs())return true;
   adj[x].pop();adj[y].pop();M[x]=M[y]=-1;blocked[x]=blocked[y]=0;
  }
  return false;
 }
 dfs();return {p,sol,nodes,oracles,steps,capped:stop};
}
for(let p=2;p<=16;p+=2){const R=scan(p);if(R.capped||R.sol)throw R;printResult(R);}
