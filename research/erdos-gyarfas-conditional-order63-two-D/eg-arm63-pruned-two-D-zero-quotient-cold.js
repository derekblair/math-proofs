
function choose(A,k,at=0,P=[],out=[]){if(!k){out.push(P.slice());return out;}for(let i=at;i+k<=A.length;i++){P.push(A[i]);choose(A,k-1,i+1,P,out);P.pop();}return out;}
function g(N,E){let G=Array.from({length:N},()=>[]);for(const [u,v] of E)put(G,u,v);return G;}
function put(G,u,v){G[u].push(v);G[v].push(u);}
function pop(G,u,v){if(G[u].pop()!==v||G[v].pop()!==u)throw "undo";}
function reach(G,u,v,L){const seen=new Uint8Array(G.length);seen[u]=1;
 function dfs(x,d){if(x===v)return true;if(d===L)return false;
  for(const y of G[x])if(!seen[y]){seen[y]=1;const ok=dfs(y,d+1);seen[y]=0;if(ok)return true;}
  return false;
 }
 return dfs(u,0);
}
function skeleton(over){
 const rows=[[0,1],[],[0],[1],over?[2,3]:[2,3],over?[2,4]:[4,5]],E=[],P=[];
 const Z=Array.from({length:7},(_,i)=>i), cnt=Z.map(()=>3);
 for(const r of rows)for(const a of r)cnt[a]--;
 for(let i=0;i<7;i++)for(let j=0;j<cnt[i];j++){P.push(rows.length);rows.push([i]);}
 if(rows.length!==19)throw rows;
 for(let i=0;i<19;i++)for(let z of rows[i])E.push([i,19+z]);
 E.push([2,26],[4,26],[3,27],[5,27]);
 return {rows,E,P,Z};
}
function state(over,w){
 const {rows,E,P,Z}=skeleton(over), R=g(52,E),cap=[1,3,1,1,0,0,...Array(13).fill(2)];
 let H=[],idx=28;
 if(reach(R,0,w,6))return null;
 put(R,0,idx);put(R,w,idx++);cap[0]--;cap[w]--;H.push([0,w]);
 const pairs=[];
 for(let a=0;a<7;a++)for(let b=a+1;b<7;b++)if(!reach(R,19+a,19+b,4))pairs.push([a,b]);
 const pools=Z.map(a=>rows.flatMap((r,i)=>r.length===1&&r[0]===a&&cap[i]>0?[i]:[]));
 const slack=Z.map((a,i)=>pools[i].reduce((n,v)=>n+cap[v],0)-pairs.filter(e=>e.includes(a)).length);
 if(slack.some(v=>v<0||v>1)||slack.reduce((n,x)=>n+x,0)!==cap[1])return {w,rows,slack,invalid:true};
 return {w,rows,E,R,cap,H,pairs,pools,slack};
}
function sizing(){
 let a=state(true,1),b=[];
 for(let w of [2,3,...Array.from({length:13},(_,i)=>6+i)]){
  const t=state(false,w);if(t)b.push([w,t.rows[w],t.slack,!!t.invalid]);
 }
 return [{pairs:a?.pairs,slack:a?.slack,invalid:a?.invalid},b];
}

function solve(){
 const S=state(true,1);
 const {R,cap,pairs,pools,rows,E}=S, path=E.concat([[0,28],[1,28]]), out={uHooks:[],hNodes:0,ordinaryComplete:0,pNodes:0,pBase:0,checks:0,dead:0,allPairs:0,found:null,capped:false};
 const touched=Array(19).fill(0);touched[0]=touched[1]=1;
 let nodes=0;const start=Date.now();
 function done(){return (++nodes>=200000||(nodes%512===0&&Date.now()-start>12000));}
 function push(a,b,e){put(R,a,e);put(R,b,e);path.push([a,e],[b,e]);cap[a]--;cap[b]--;touched[a]++;touched[b]++;}
 function undo(a,b,e){pop(R,b,e);pop(R,a,e);path.pop();path.pop();cap[a]++;cap[b]++;touched[a]--;touched[b]--;}
 const u1=pools[3][0],u2=pools[4][0];out.uHooks=[u1,u2];
 if(reach(R,1,u1,6))throw "first hook";push(1,u1,29);
 if(reach(R,1,u2,6))throw "second hook";push(1,u2,30);
 const available=Array.from({length:16},(_,i)=>28+i);
 function deficient(){
  out.ordinaryComplete++;
  const allowed=available.map((a,i)=>available.filter((b,j)=>i!==j&&!reach(R,a,b,6)));
  if(allowed.some(A=>!A.length)){out.dead+=allowed.filter(A=>!A.length).length;out.allPairs+=120;if(allowed.some(A=>A.length))throw {allowed};return false;}
  out.pBase++;
  function dfs(A,v){
   out.pNodes++;if(done()){out.capped=true;return true;}
   if(!A.length){out.found=path.slice();return true;}
   let i=-1,C=null;
   for(const a of A){
    const opts=allowed[a-28].filter(b=>A.includes(b)&&!reach(R,a,b,6));out.checks+=allowed[a-28].length;
    if(!opts.length)return false;
    if(i<0||opts.length<C.length){i=a;C=opts;}
   }
   for(const b of C){
    put(R,i,v);put(R,b,v);path.push([i,v],[b,v]);
    if(dfs(A.filter(x=>x!==i&&x!==b),v+1))return true;
    pop(R,b,v);pop(R,i,v);path.pop();path.pop();
   }
   return false;
  }
  return dfs(available,44);
 }
 function canonical(a,i){
  if(cap[i]<=0)return false;
  return true; // no private point symmetry

  return !pools[a].some(j=>j>=6&&j<i&&!touched[j]&&cap[j]===cap[i]);
 }
 function fill(Q,e){
  out.hNodes++;
  if(done()){out.capped=true;return true;}
  if(!Q.length){
   if(cap.some(Boolean))throw cap;
   return deficient();
  }
  let k=-1,C=null;
  for(let l=0;l<Q.length;l++){
   const [a,b]=Q[l],N=[];
   for(const i of pools[a])if(canonical(a,i))for(const j of pools[b])if(canonical(b,j)&&!reach(R,i,j,6))N.push([i,j]);
   if(!N.length)return false;
   if(k<0||N.length<C.length){k=l;C=N;}
  }
  const M=Q.filter((_,l)=>l!==k);
  for(const [i,j] of C){
   push(i,j,e);
   if(fill(M,e+1))return true;
   undo(i,j,e);
  }
  return false;
 }
 fill(pairs,31);
 return {...out,elapsed:Date.now()-start};
}
function printResult(r){console.log(JSON.stringify(r));}
const R=solve();if(R.capped||R.found)throw R;if(R.hNodes!==627||R.ordinaryComplete!==72||R.dead!==1152||R.allPairs!==8640||R.pBase!==0)throw R;printResult(R);
