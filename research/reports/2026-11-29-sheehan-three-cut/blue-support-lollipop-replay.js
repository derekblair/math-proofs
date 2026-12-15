
const n=12,red0=Array.from({length:n},(_,i)=>[i,(i+1)%n]);
const B0=[[0,8,4],[2,6,10],[7,1,5,3,9,11]];
const blue=B0.flatMap(C=>C.map((v,i)=>[v,C[(i+1)%C.length]]));
function cutAudit(s,t) {
 let adj=Array.from({length:n},()=>[]);
 for(const [u,v] of red0){adj[u].push([v,0]);adj[v].push([u,0]);}
 for(const [i,[u,v]] of blue.entries()){adj[u].push([v,1<<i]);adj[v].push([u,1<<i]);}
 let paths=[];
 function dfs(p,seen,M){let v=p.at(-1);if(p.length===n){paths.push({p,M});return;}for(let [w,k] of adj[v])if(!(seen>>w&1))dfs(p.concat(w),seen|1<<w,M|k)}
 dfs([s,t],(1<<s)|(1<<t),0);
 let rows=[],wrong=0,wrongExact=0;
 for(let Q=0;Q<1<<blue.length;Q++){
  let full=0,almost=0,cyc=0,fullExactRed=0,almostExact=0,cycExact=0,variants=[],fullP=[];
  for(let {p,M} of paths){
   let w=p.at(-1),drop=Q&~M;
   if(!drop){full++;fullP.push(p);}
   if(drop && !(drop&(drop-1)) && blue[Math.log2(drop)].includes(w)){almost++;variants.push(p);}
   const close=adj[w].find(([j])=>j===s);
   if(close&&!(Q&~(M|close[1])))cyc++;
   if(close&&(M|close[1])===Q)cycExact++;
   if(M===Q&&red0.some(([a,b])=>(a===w&&b===p[p.length-2])||(b===w&&a===p[p.length-2])))fullExactRed++;
   if((M&~Q)===0&&drop && !(drop&(drop-1)) && blue[Math.log2(drop)].includes(w))almostExact++;
  }
  if((cyc-full-almost)%2!==0)wrong++;
  if((cycExact-fullExactRed-almostExact)%2!==0)wrongExact++;
  if(cyc%2===1&&full===0&&almost===1)rows.push({Q:blue.filter((_,j)=>Q>>j&1),cyc,full,almost,variants});
 }
 rows.sort((x,y)=>y.Q.length-x.Q.length);
 return {n,s,t,nbPaths:paths.length,crossChecks:1<<blue.length,wrong,wrongExact,witness:rows[0],num:rows.length};
}

const z=cutAudit(11,0);if(z.wrong||z.wrongExact||z.nbPaths!==204)throw Error('identity failure');console.log(JSON.stringify(z));
