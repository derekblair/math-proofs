// Literal expanded cubic graph verification, independent of the bit-column rank.
const assert=(p,m)=>{if(!p)throw Error(m)};
const n=5,E=[];for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)E.push([u,v]);
const pairs=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]],op=[0,1,2,2,1,0],Q=[[[0,1],[2,3]],[[0,2],[1,3]],[[0,3],[1,2]]],inc=Array.from({length:n},()=>[]);
E.forEach(([u,v],j)=>{inc[u].push(j);inc[v].push(j)});
const patterns=[];
for(let mask=0;mask<1<<E.length;mask++){
 const ps=inc.map(a=>a.map((e,j)=>mask>>e&1?j:-1).filter(j=>j>=0));
 if(ps.some(a=>a.length!==2&&a.length!==4))continue;
 const t=Array(n);
 function rec(i){
  if(i<n){if(ps[i].length===4)for(let q=0;q<3;q++){t[i]=6+q;rec(i+1);}else{t[i]=pairs.findIndex(a=>a[0]===ps[i][0]&&a[1]===ps[i][1]);rec(i+1);}return;}
  const A=Array.from({length:E.length},()=>[]);for(let v=0;v<n;v++){const q=t[v]<6?[pairs[t[v]]]:Q[t[v]-6];for(let [a,b] of q){const x=inc[v][a],y=inc[v][b];A[x].push(y);A[y].push(x);}}
  const start=31-Math.clz32(mask),queue=[start];let seen=1<<start;for(let x of queue)for(let y of A[x])if(!(seen>>y&1)){seen|=1<<y;queue.push(y);}
  if(seen===mask)patterns.push([mask,t.slice()]);
 }
 rec(0);
}
function ok(t,j,q){return t<6?op[t]!==q:t-6===q;}
function actual(split,square){
 let V=0,port=[],edges=[],mark;
 for(let v=0;v<n;v++){if(v===square){port[v]=[V,V+1,V+2,V+3];mark=[V,V+1];edges.push([V,V+1],[V+1,V+2],[V+2,V+3],[V+3,V]);V+=4;}
 else{port[v]=Array(4);Q[split[v]][0].forEach(j=>port[v][j]=V);Q[split[v]][1].forEach(j=>port[v][j]=V+1);edges.push([V,V+1]);V+=2;}}
 let ext=E.map(([u,v],j)=>[port[u][inc[u].indexOf(j)],port[v][inc[v].indexOf(j)]]);edges.push(...ext);
 const g=Array.from({length:V},()=>[]);for(let [u,v] of edges){g[u].push(v);g[v].push(u);}assert(g.every(a=>a.length===3),'cubic');
 function count([a,b]){let h=0;const all=(1<<V)-1;function dfs(v,S){if(S===all){if(g[v].includes(a))h++;return;}for(let w of g[v])if(!(S>>w&1))dfs(w,S|1<<w);}dfs(b,1<<a|1<<b);return h;}
 return square<0?ext.map(count):count(mark);
}
let stats={patterns:patterns.length,exteriorMarks:0,squareMarks:0,totalLifted:0};
for(let z=0;z<3**n;z++){
 let split=Array.from({length:n},(_,v)=>Math.floor(z/3**v)%3),a=actual(split,-1),b=Array(E.length).fill(0);
 for(let [mask,t] of patterns)if(t.every((x,v)=>ok(x,v,split[v])))for(let e=0;e<E.length;e++)if(mask>>e&1)b[e]++;
 a.forEach((x,j)=>{assert(x===b[j]&&x%2===0,'external lift');stats.exteriorMarks++;stats.totalLifted+=x;});
}
for(let v=0;v<n;v++)for(let z=0;z<3**(n-1);z++){
 let split=[],w=z;for(let i=0;i<n;i++)if(i===v)split.push(-1);else{split.push(w%3);w=Math.floor(w/3);}
 const a=actual(split,v);let b=0;for(let [m,t] of patterns)if((620>>t[v]&1)&&t.every((x,i)=>i===v||ok(x,i,split[i])))b++;
 assert(a===b&&a%2===0,'square lift');stats.squareMarks++;stats.totalLifted+=a;
}
console.log(JSON.stringify(stats));