const assert=require("node:assert/strict");
const b=i=>1n<<BigInt(i);
function cycles(size,es,fn){
 const adj=Array.from({length:size},()=>[]);
 es.forEach(([u,v],j)=>{adj[u].push([v,j]);if(u!==v)adj[v].push([u,j]);});
 for(let s=0;s<size;s++){
  const start=b(s);
  function dfs(u,vs,ed,first,last,k){
   for(const [v,e] of adj[u]){
    const eid=b(e);if(ed&eid)continue;
    if(v===s){if(k===0||first<e)fn(vs,ed|eid);continue;}
    if(v>s&&!(vs&b(v)))dfs(v,vs|b(v),ed|eid,k===0?e:first,e,k+1);
   }
  }
  dfs(s,start,0n,-1,-1,0);
 }
}
function dom(es,vs){return es.every(([a,c])=>vs&(b(a)|b(c)));}
function graph(w){
 const n=w.length,m=n/3,E=w.map((_,i)=>[i,(i+1)%n]).concat(w.map((x,i)=>[i,n+x]));
 return [n+m,E];
}

const cases=[
 [[0,1,3,0,2,1,2,3,0,1,3,2], [0,0,0,0,1,4,15,24,24,12,3,0,1]],
 [[0,1,3,2,0,1,3,2,1,2,0,3], [0,0,0,0,0,0,17,24,16,8,4,0,1]]
];
for(const [w,expected] of cases){
 const [m,E]=graph(w),T=[];
 const q=new Map();
 for(const [a,b] of E.slice(0,w.length)){
  const x=w[a],y=w[b],k=Math.min(x,y)+','+Math.max(x,y);
  q.set(k,(q.get(k)??0)+1);
 }
 assert.equal(q.size,6);assert([...q].every(([k,v])=>k[0]!==k[2]&&v===2));
 const bins=expected.map(()=>0);
 cycles(m,E,(vs,ed)=>{
  if(!dom(E,vs))return;
  let cost=0;for(let j=0;j<w.length;j++)if(ed&(1n<<BigInt(j)))cost++;
  bins[cost]++;T.push({cost,mask:ed.toString(16)});
 });
 assert.deepEqual(bins,expected);
 console.log(JSON.stringify({w,bins,min:T.sort((x,y)=>x.cost-y.cost)[0]}));
}

