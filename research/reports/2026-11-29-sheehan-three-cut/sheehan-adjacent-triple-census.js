function huntAdjacent(){const stats=[];for(let n=5;n<=9;n++){
const R=Array.from({length:n},(_,i)=>i), all=(1<<n)-1,edge=(u,v)=>u<v?u*n+v:v*n+u,es=P=>P.map((v,i)=>edge(v,P[(i+1)%n])),re=es(R),rs=new Set(re);let cnt=0, hit=null;
function blue(P,V){let u=P.at(-1);if(V!==all){for(let w=1;w<n;w++)if(!(V>>w&1)&&!rs.has(edge(u,w)))blue([...P,w],V|1<<w);return}
if(P[1]>u||rs.has(edge(u,0)))return;cnt++;if(hit)return;let aa=R.map(()=>[]);
for(let e of [...re,...es(P)]){let a=e/n|0,b=e%n;aa[a].push(b);aa[b].push(a)}
let hm=[];function dfs(Q,V){let u=Q.at(-1);if(V===all){if(Q[1]<u&&aa[u].includes(0))hm.push(es(Q));return}for(let w of aa[u])if(!(V>>w&1))dfs([...Q,w],V|1<<w);}dfs([0],1);
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){if(Number(j===i+1)+Number(k===j+1)+Number(i===0&&k===n-1)!==1)continue;let mm=[re[i],re[j],re[k]];if(hm.every(h=>h.every(e=>rs.has(e))||!mm.every(e=>h.includes(e))))hit={n,R,B:P,mm:mm.map(e=>[e/n|0,e%n]),H:hm.length};}
}blue([0],1);stats.push(cnt);if(hit)return {hit,stats};}return {stats};}
function huntWedge(){const stats=[];for(let n=5;n<=9;n++){
const R=Array.from({length:n},(_,i)=>i), all=(1<<n)-1,edge=(u,v)=>u<v?u*n+v:v*n+u,es=P=>P.map((v,i)=>edge(v,P[(i+1)%n])),re=es(R),rs=new Set(re);let cnt=0, hit=null;
function blue(P,V){let u=P.at(-1);if(V!==all){for(let w=1;w<n;w++)if(!(V>>w&1)&&!rs.has(edge(u,w)))blue([...P,w],V|1<<w);return}
if(P[1]>u||rs.has(edge(u,0)))return;cnt++;if(hit)return;let aa=R.map(()=>[]);
for(let e of [...re,...es(P)]){let a=e/n|0,b=e%n;aa[a].push(b);aa[b].push(a)}
let hm=[];function dfs(Q,V){let u=Q.at(-1);if(V===all){if(Q[1]<u&&aa[u].includes(0))hm.push(es(Q));return}for(let w of aa[u])if(!(V>>w&1))dfs([...Q,w],V|1<<w);}dfs([0],1);
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){if(Number(j===i+1)+Number(k===j+1)+Number(i===0&&k===n-1)!==1)continue;let start=j===i+1?i:k===j+1?j:k; if(!aa[start].includes((start+2)%n))continue;let mm=[re[i],re[j],re[k]];if(hm.every(h=>h.every(e=>rs.has(e))||!mm.every(e=>h.includes(e))))hit={n,R,B:P,mm:mm.map(e=>[e/n|0,e%n]),H:hm.length};}
}blue([0],1);stats.push(cnt);if(hit)return {hit,stats};}return {stats};}
const A=huntAdjacent(), B=huntWedge();
const expect=(X,n,H)=>{if(X.hit.n!==n||X.hit.H!==H)throw Error('census mismatch');};
expect(A,7,23); expect(B,8,30);
console.log(JSON.stringify({A,B},null,2));