
function solve(CAP=2000000,WALL=12000,dfsOracle=false){
 const n=54,G=Array.from({length:n},()=>[]),P=[],H=[];
 const cap=Array.from({length:17},(_,j)=>j===0?0:j<5?2:3),dg=Array(17).fill(0),begin=Date.now();
 const S={Rnodes:0,ABnodes:0,Hbases:0,slotBases:0,pairNodes:0,pathQueries:0,w:null,cap:false,partial:null};
 let nt=0;
 function stop(){return ++nt>=CAP||((nt&255)===0&&Date.now()-begin>WALL);}
 function put(a,b){G[a].push(b);G[b].push(a);P.push([a,b]);}
 function pop(a,b){if(G[a].pop()!==b||G[b].pop()!==a)throw "undo";P.pop();}
 function old(a,b,L){
  S.pathQueries++;
  const d=new Int8Array(n);d.fill(-1);d[a]=0;
  if(dfsOracle){function go(u,s){if(u===b)return true;if(s===L)return false;for(let w of G[u])if(d[w]<0){d[w]=s+1;const r=go(w,s+1);d[w]=-1;if(r)return true;}return false;}return go(a,0);}
  const q=[a];for(let u of q)if(d[u]<L)for(let v of G[u])if(d[v]<0){if(v===b)return true;d[v]=d[u]+1;q.push(v);}return false;
 }
 const Etype=[];
 function add(a,b,t){const m=20+H.length;H.push([a,b]);Etype.push(t);dg[a]++;dg[b]++;put(a,m);put(b,m);return m;}
 function sub(a,b){const m=19+H.length;pop(b,m);pop(a,m);H.pop();Etype.pop();dg[a]--;dg[b]--;}
 for(let a of [0,1,2])put(a,17);for(let a of [0,3,4])put(a,18);put(0,19);
 for(const [a,b] of [[1,5],[1,6],[2,7],[2,8]])add(a,b,0);
 for(const [a,b] of [[3,9],[3,10],[4,11],[4,12]])add(a,b,1);
 for(let [a,b] of [[13,14],[15,16]]){let e=add(a,b,2);put(e,42+e-28);put(19,42+e-28);}
 function slots(){
  S.Hbases++;
  const X=Etype.map((t,i)=>[t,20+i]).filter(([t])=>t!==2);
  if(X.length!==20)throw X;
  const ok=(t,s)=>t===0&&s===4||t===4&&s===0||t===1&&s===3||t===3&&s===1||t===5&&s===5;
  const opt=new Map(X.map(([t,u])=>[u,X.filter(([s,v])=>u!==v&&ok(t,s)&&!old(u,v,6)).map(x=>x[1])]));
  if(!S.partial)S.partial={edges:P.slice(),types:Etype.slice(),stranded:X.filter(x=>!opt.get(x[1]).length).map(x=>x[1])};
  if([...opt.values()].some(t=>!t.length))return false;
  S.slotBases++;
  function pair(U,p){
   S.pairNodes++;if(stop()){S.cap=true;return true;}
   if(!U.length){S.w={edges:P.slice(),types:Etype.slice()};return true;}
   let i=-1,C=null;
   for(const u of U){const A=opt.get(u).filter(v=>U.includes(v)&&!old(u,v,6));if(!A.length)return false;if(i<0||A.length<C.length){i=u;C=A;}}
   for(const j of C){put(i,p);put(j,p);if(pair(U.filter(x=>x!==i&&x!==j),p+1))return true;pop(j,p);pop(i,p);}
   return false;
  }
  return pair(X.map(x=>x[1]),44);
 }
 function AB(a){
  S.ABnodes++;if(stop()){S.cap=true;return true;}
  if(a===9){if(dg.slice(9,13).some(x=>x!==3))return false;return slots();}
  const k=3-dg[a];
  function row(b,j){
   if(!j)return AB(a+1);
   for(let v=b;v<=13-j;v++)if(dg[v]<3&&!old(a,v,6)){add(a,v,5);if(row(v+1,j-1))return true;sub(a,v);}
   return false;
  }
  return row(9,k);
 }
 function RR(a,prev=0,half=0,ac=0,bc=0){
  S.Rnodes++;if(stop()){S.cap=true;return true;}
  if(a===17)return (ac===4&&bc===4)&&AB(5);
  for(let b=5;b<=12;b++)if(dg[b]<3&&!old(a,b,6))for(let c=b+1;c<=12;c++)if(dg[c]<3&&!old(a,c,6)){
   const key=13*b+c;
   if(a%2===0&&key<=prev||a===15&&key<half)continue;
   const t=Number(b<9)+Number(c<9);if(ac+t>4||bc+2-t>4)continue;
   add(a,b,b<9?3:4);if(old(a,c,6)){sub(a,b);continue;}
   add(a,c,c<9?3:4);if(RR(a+1,key,a===13?key:half,ac+t,bc+2-t))return true;sub(a,c);sub(a,b);
  }
  return false;
 }
 RR(13);S.ms=Date.now()-begin;return S;
}

const cold=process.argv[2]==="cold";
const q=solve(2000000,20000,cold);console.log(JSON.stringify(q));
if(q.cap||q.w)process.exitCode=2;
else if(JSON.stringify(["Rnodes","ABnodes","Hbases","slotBases","pairNodes","pathQueries"].map(k=>q[k]))!=="[6541,44072,8544,48,112,785890]")throw Error("receipt mismatch");
