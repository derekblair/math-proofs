
function compose(X,Y,parallel){
 const shift=X.n, map=(i)=>{
  if(i===Y.s)return parallel?X.s:X.t;
  if(parallel&&i===Y.t)return X.t;
  return shift+i;
 };
 const E=[...X.E,...Y.E.map(e=>e.map(map))], s=X.s,t=parallel?X.t:map(Y.t);
 const vals=[...new Set(E.flat())], ids=new Map(vals.map((x,i)=>[x,i]));
 return {E:E.map(e=>e.map(x=>ids.get(x))),s:ids.get(s),t:ids.get(t),n:vals.length};
}
function simple(E){return new Set(E.map(e=>[...e].sort((a,b)=>a-b).join(","))).size===E.length}
function adj(n,E){const A=Array.from({length:n},()=>[]);for(const [u,v] of E){A[u].push(v);A[v].push(u)}return A}
function c4(A){return A.some((N,i)=>A.slice(i+1).some(M=>N.filter(x=>M.includes(x)).length>=2))}
function iso(X,Y){
 if(X.n!==Y.n||X.E.length!==Y.E.length)return false;
 const A=adj(X.n,X.E), B=adj(Y.n,Y.E), m=Array(X.n).fill(-1);
 m[X.s]=Y.s;m[X.t]=Y.t;
 const rec=i=>{
  if(i===X.n)return X.E.every(([u,v])=>B[m[u]].includes(m[v]));
  if(m[i]>=0)return rec(i+1);
  for(let j=0;j<Y.n;j++) if(!m.includes(j)&&A[i].length===B[j].length){m[i]=j;if(rec(i+1))return true;m[i]=-1;}
  return false;
 };
 return rec(0);
}
const edge={n:2,s:0,t:1,E:[[0,1]]};
const path=compose(edge,edge,false), tri=compose(path,edge,true);
const stemL=compose(edge,tri,false),stemR=compose(tri,edge,false),stemBoth=compose(stemL,edge,false);
const shapes=[edge,path,tri,stemL,stemR,stemBoth];
const dp=[[],[edge]];let tried=0;
for(let m=2;m<=12;m++){
 const states=[];
 for(let i=1;i<m;i++)for(const X of dp[i])for(const Y of dp[m-i])for(const op of [false,true]){
  const G=compose(X,Y,op);tried++;
  if(!simple(G.E))continue;
  const A=adj(G.n,G.E);if(c4(A)||A.filter((N,u)=>u!==G.s&&u!==G.t&&N.length===2).length>1)continue;
  if(!shapes.some(H=>iso(G,H)))throw G;
  if(!states.some(H=>iso(G,H)))states.push(G);
 }
 dp.push(states);
}
function connected(A,excluded=-1){
 let root=A.findIndex((_,i)=>i!==excluded),S=new Set([root]),Q=[root];
 while(Q.length)for(const z of A[Q.pop()])if(z!==excluded&&!S.has(z)){S.add(z);Q.push(z)}
 return S.size===A.length-(excluded>=0?1:0);
}
function k4minor(A){
 const n=A.length, cls=Array(n).fill(-1);
 const rec=i=>{
  if(i<n){for(let j=0;j<5;j++){cls[i]=j;if(rec(i+1))return true;}return false;}
  for(let j=1;j<=4;j++){
   const r=cls.indexOf(j);if(r<0)return false;
   const S=new Set([r]),Q=[r];while(Q.length)for(const z of A[Q.pop()])if(cls[z]===j&&!S.has(z)){S.add(z);Q.push(z)}
   if(S.size!==cls.filter(x=>x===j).length)return false;
   const contacts=new Set([...S].flatMap(x=>A[x].map(v=>cls[v])));
   for(let c=j+1;c<=4;c++)if(!contacts.has(c))return false;
  }
  return true;
 };
 return rec(0);
}
let labelled=0, test=0;
for(let n=3;n<=7;n++){
 const es=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)es.push([i,j]);
 for(let k=0;k<(1<<es.length);k++){
  labelled++;
  const A=adj(n,es.filter((_,i)=>k&(1<<i)));
  if(A.some(N=>N.length<2)||A.filter(N=>N.length===2).length>2||c4(A)||!A.every((_,i)=>connected(A,i)))continue;
  test++;if(!k4minor(A))throw A;
 }
}
const sharp=[[0,1],[1,2],[2,0],[3,4],[4,5],[5,3],[0,3],[1,6],[6,4]], AS=adj(7,sharp);
const cy=new Set();
for(let r=0;r<7;r++){const dfs=(u,p)=>{for(const v of AS[u])if(v===r&&p.length>=3)cy.add(p.length);else if(!p.includes(v))dfs(v,[...p,v]);};dfs(r,[r]);}
if(k4minor(AS)||!AS.every((_,i)=>connected(AS,i))||AS.filter(N=>N.length===2).length!==3||[...cy].some(x=>x>=4&&Number.isInteger(Math.log2(x))))throw AS;
const pe=[];for(let i=0;i<5;i++){pe.push([i,(i+1)%5],[i,i+5],[i+5,5+(i+2)%5]);}
const AP=adj(10,pe.filter(([u,v])=>!(u===0&&v===5)));
if(c4(AP)||!AP.every((_,i)=>connected(AP,i))||AP.filter(N=>N.length===2).length!==2||!k4minor(AP))throw AP;
console.log({petersenControl:true,tried,kept:dp.map(x=>x.length).slice(1),labelled,test,sharpCycles:[...cy].sort((a,b)=>a-b)});
