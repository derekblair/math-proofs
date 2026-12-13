
function run(mode,CAP=250000,WALL=10000,literal=false){
 const n=54,g=Array.from({length:n},()=>[]),P=[],H=[],T=[];
 const side=[[],[]];for(let v=7;v<=16;v++)side[(v-7)%2].push(v);
 const cyclic=mode===0?[[6,7,8,9,10,11,12,13,14,15,16]]:[[6,7,8,9,10],[11,12,13,14,15,16]];
 const O={mode,routes:0,H:0,roots:0,bases:0,pair:0,queries:0,w:null,partial:null,cap:false};
 let nt=0,start=Date.now();const limit=()=>++nt>=CAP||((nt&127)===0&&Date.now()-start>WALL);
 function put(a,b){g[a].push(b);g[b].push(a);P.push([a,b]);}
 function pop(a,b){if(g[a].pop()!==b||g[b].pop()!==a)throw "undo";P.pop();}
 function old(a,b){
  O.queries++;const d=new Int8Array(n);d.fill(-1);d[a]=0;
  if(literal){function go(u,s){if(u===b)return true;if(s===6)return false;for(const v of g[u])if(d[v]<0){d[v]=s+1;const r=go(v,s+1);d[v]=-1;if(r)return true;}return false;}return go(a,0);}
  const q=[a];for(const u of q)if(d[u]<6)for(const v of g[u])if(d[v]<0){if(v===b)return true;d[v]=d[u]+1;q.push(v);}return false;
 }
 function ord(a,b,t){const m=20+H.length;H.push([a,b]);T.push(t);put(a,m);put(b,m);}
 function un(a,b){const m=19+H.length;pop(b,m);pop(a,m);H.pop();T.pop();}
 for(let u=0;u<=2;u++)put(u,17);for(let v=3;v<=5;v++)put(v,18);put(6,19);ord(0,3,0);put(19,42);put(20,42);
 for(let C of cyclic)for(let i=0;i<C.length;i++){const a=C[i],b=C[(i+1)%C.length];if(old(a,b))throw "fixed cycle";ord(a,b,1);}
 function leaf(){
  O.H++;
  for(let j=1;j<=11;j++){const r=20+j;if(old(19,r))continue;
   if(limit()){O.cap=true;return true;}
   O.roots++;put(r,43);put(19,43);
   if(!O.partial)O.partial={E:P.slice(),r};
   const A=Array.from({length:21},(_,i)=>21+i).filter(x=>x!==r);
   const opt=A.map(u=>A.filter(v=>v!==u&&!old(u,v)));
   if(opt.every(x=>x.length)){
    O.bases++;
    function pair(U,l){
     O.pair++;if(limit()){O.cap=true;return true;}
     if(!U.length){O.w={E:P.slice(),r};return true;}
     let i=-1,C=null;
     for(let u of U){let B=opt[A.indexOf(u)].filter(v=>U.includes(v)&&!old(u,v));if(!B.length)return false;if(i<0||B.length<C.length){i=u;C=B;}}
     for(let v of C){put(i,l);put(v,l);if(pair(U.filter(x=>x!==i&&x!==v),l+1))return true;pop(v,l);pop(i,l);}
     return false;
    }
    if(pair(A,44))return true;
   }
   pop(19,43);pop(r,43);
  }
  return false;
 }
 function route(u){
  O.routes++;if(limit()){O.cap=true;return true;}
  if(u===6)return leaf();
  const list=side[+(u>=3)],need=(u%3===0?1:2);
  function row(j,k){
   if(!k)return route(u+1);
   for(let i=j;i<=list.length-k;i++){const v=list[i];
    if(g[v].some(l=>H[l-20]?.some(x=>x<6))||old(u,v))continue;
    ord(u,v,2);if(row(i+1,k-1))return true;un(u,v);
   }
   return false;
  }
  return row(0,need);
 }
 route(0);O.ms=Date.now()-start;return O;
}

const cold=process.argv[2]==="cold",keys=["routes","H","roots","bases","pair","queries"];
const expected=[[184,52,140,0,0,54323],[188,48,96,0,0,37592]];
for(let i=0;i<2;i++){const q=run(i,10000,180000,cold);console.log(JSON.stringify(q));
 if(q.cap||q.w){process.exitCode=2;break;}
 if(JSON.stringify(keys.map(k=>q[k]))!==JSON.stringify(expected[i]))throw Error("receipt mismatch");
}
