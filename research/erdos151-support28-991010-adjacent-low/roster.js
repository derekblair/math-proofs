
const q=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
const P=[[0,1,2,3],[1,0,2,3],[0,1,3,2],[1,0,3,2]].map(p=>q.map(([a,b])=>q.findIndex(([i,j])=>i===Math.min(p[a],p[b])&&j===Math.max(p[a],p[b]))));
const jobs=new Map();
for(let w=0;w<4096;w++){
 const R=q.map((_,i)=>(w>>(2*i))&3);if(R[5]!==1||R.every(x=>x))continue;
 const rc=P.map(p=>p.map(i=>R[i]).join('')).sort()[0];
 const f=Math.min(...P.map(p=>p.reduce((a,i,j)=>a|(Number(R[i]>0)<<j),0)));
 if(!jobs.has(f))jobs.set(f,new Set());jobs.get(f).add(rc);
}
const x=[...jobs].sort((a,b)=>a[0]-b[0]);
for(const [f,R] of x)console.log(f,R.size);
