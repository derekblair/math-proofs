const printResult = v => console.log(JSON.stringify(v));
const p=14, F=[[1,26],[2,7],[3,32],[6,31],[24,29]];
const N=32, adj=Array.from({length:N+1},(_,i)=>[i-1,i+1].filter(v=>v>=0&&v<=N));
for(let [a,b] of F){adj[a].push(b);adj[b].push(a);}
const paths=[
 [0,1,2,3,32],
 [0,1,2,7,6,31,32],
 [14,13,12,11,10,9,8,7,2,3,4,5,6,31,32],
 [14,13,12,11,10,9,8,7,6,31,30,29,28,27,26,1,0],
 [14,13,12,11,10,9,8,7,2,1,26,25,24,29,30,31,32],
];
for(const R of paths)if(new Set(R).size!==R.length||R.slice(1).some((v,i)=>!adj[R[i]].includes(v)))throw R;
const dy=x=>x>=4&&(x&(x-1))===0;
function scan(a,b,excludeEdge){
 const W=[a],S=new Set([a]);let hit;
 function walk(u){
  if(u===b){if(dy(W.length))hit=W.slice();return;}
  for(let v of adj[u])if(!S.has(v)&&!(excludeEdge&&(u===a&&v===b||u===b&&v===a))){
   S.add(v);W.push(v);walk(v);W.pop();S.delete(v);if(hit)return;
  }
 }
 walk(a);return hit;
}
for(let a=0;a<=N;a++)for(let b of adj[a])if(a<b&&scan(a,b,true))throw [a,b];
const matched=new Set(F.flat()), blockers=[];
for(let y=3;y<=N;y+=2)if(!matched.has(y)){
 const z=scan(0,y,false);if(!z)throw y;blockers.push({candidate:y,oldPathLength:z.length-1,path:z});
}
printResult({p,F,lengths:paths.map(z=>z.length-1),blockers});
