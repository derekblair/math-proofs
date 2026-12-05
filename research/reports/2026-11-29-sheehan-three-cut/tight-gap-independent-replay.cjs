// Independent fixture checks: direct marked Hamilton-path enumeration.
const assert=(x,m)=>{if(!x)throw Error(m)};
function edges(n,F){const C=Array.from({length:n},(_,i)=>[i,(i+1)%n]),B=F.flatMap(c=>c.map((v,i)=>[v,c[(i+1)%c.length]]));return {C,B};}
function inspect(n,E,A,root){
 const g=Array.from({length:n},()=>[]);for(let [u,v] of E){g[u].push(v);g[v].push(u);}const ends=new Map;let H=0,P=0;const full=(1<<n)-1;
 function dfs(v,S){if(S===full){ends.set(v,(ends.get(v)??0)+1);P++;assert(g[v].length%2===1,'odd endpoint');if(g[v].includes(root))H++;return;}for(let w of g[v])if(!(S>>w&1))dfs(w,S|1<<w);}
 dfs((root+1)%n,(1<<root)|(1<<((root+1)%n)));assert(H>=2&&H%2===0,'marked alternate');
 // direct components and degree conditions
 const seen=new Set;let components=0;for(let i=0;i<n;i++)if(!(A>>i&1)&&!seen.has(i)){components++;const q=[i];seen.add(i);for(let v of q)for(let w of g[v])if(!(A>>w&1)&&!seen.has(w)){seen.add(w);q.push(w);}}
 assert(components===A.toString(2).replace(/0/g,'').length,'tight cut');
 return {P,H,ends:[...ends],evenOutside:g.map((a,i)=>i).filter(i=>!(A>>i&1)&&g[i].length%2===0)};
}
const n=10,F=[[1,6,2,0,5],[7,9,4,8,3]],{C,B}=edges(n,F),selected=[[3,7],[4,9],[6,1],[0,2]];
const key=([a,b])=>a<b?a+','+b:b+','+a;assert(selected.every(e=>B.map(key).includes(key(e))),'actual chords');
const direct=inspect(n,C.concat(selected),1<<2,2);
let tested=0,stable=0;
for(let a=1;a<1<<n;a++){
 if(C.some(([u,v])=>(a>>u&1)&&(a>>v&1)))continue;
 stable++;
 let g=Array(n),k=0,s=31-Math.clz32(a);for(let z=1;z<=n;z++){let i=(s+z)%n;if(a>>i&1)k++;else g[i]=k;}
 for(let b=0;b<1<<B.length;b++){
  tested++;let deg=Array(n).fill(0),ok=true;
  for(let i=0;i<B.length;i++)if(b>>i&1){const [u,v]=B[i];if(!(a>>u&1)&&!(a>>v&1)&&g[u]!==g[v]){ok=false;break;}deg[u]++;deg[v]++;}
  if(ok&&deg.every((d,i)=>(a>>i&1)||d%2===1))throw Error('all-outside-odd witness');
 }
}
console.log(JSON.stringify({n,stable,tested,direct}));
for(const m of [2,4]){
 const n=5*m,C=Array.from({length:n},(_,i)=>[i,(i+1)%n]),F=[Array.from({length:m},(_,i)=>[5*i,5*i+2,5*i+4,5*i+1,5*i+3]).flat()],B=edges(n,F).B;
 let A=0,selected=[];for(let i=0;i<m;i+=2){const a=5*i,b=5*(i+1);A|=(1<<a)|(1<<(a+4));selected.push([a+1,a+3],[a,a+2],[b,b+2],[b+1,b+4],[b+3,(b+5)%n]);}
 assert(selected.every(e=>B.map(key).includes(key(e))),'family chord');
 console.log(JSON.stringify({m,verified:inspect(n,C.concat(selected),A,0)}));
}