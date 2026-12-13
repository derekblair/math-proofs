const printResult = x => console.log(JSON.stringify(x));

function orderedTrees(M, binary=false){
 const T=Array.from({length:M+1},()=>[]);T[1].push([]);
 for(let n=3;n<=M;n++){
  function split(rest,k,arr){
   if(rest===0){
    if(k<2||(binary&&k!==2))return;
    const mk=(i,cc)=>{if(i===arr.length){T[n].push(cc);return}for(const t of T[arr[i]])mk(i+1,[...cc,t]);};
    mk(0,[]);return;
   }
   if(binary&&k===2)return;
   for(let s=1;s<=rest;s++)if(T[s].length)split(rest-s,k+1,[...arr,s]);
  }
  split(n-1,0,[]);
 }
 return T;
}
function treeGraph(shape){
 const E=[], leaves=[];let n=0;
 const go=(T)=>{const u=n++;if(T.length)for(const c of T){const v=go(c);E.push([u,v]);}else leaves.push(u);return u;};
 go(shape);return {n,E,leaves};
}
function edges(G,mode){
 const t=G.E.slice();
 if(mode==="H"){const k=G.n++;t.push([k,0]);const l=[k,...G.leaves];for(let i=0;i<l.length;i++)t.push([l[i],l[(i+1)%l.length]]);}
 else {for(let i=1;i<G.leaves.length;i++)t.push([G.leaves[i-1],G.leaves[i]]);}
 return t;
}
function cycle(n,E,L){
 const A=Array.from({length:n},()=>[]);
 for(const [u,v] of E){A[u].push(v);A[v].push(u);}
 for(let s=0;s<n;s++){
  const f=(u,U,k)=>{
   if(k===L-1)return A[u].includes(s);
   for(const v of A[u])if(v>s&&!(U&(1<<v))&&f(v,U|(1<<v),k+1))return true;
   return false;
  };
  if(f(s,1<<s,0))return true;
 }
 return false;
}
const route=(n,E,a,b)=>{
 let C=new Set();const f=(u,U,z)=>{if(u===b){C.add(z);return;}for(const e of E)if(e.includes(u)){
   const v=e.find(x=>x!==u);if(!U.includes(v))f(v,[...U,v],z+1);
 }};f(a,[a],0);return [...C].sort((x,y)=>x-y);
};
const T=orderedTrees(12);let shapes=0, cuts=0, outer=0, inner=0, k4=0, safe=[];
for(let n=1;n<T.length;n++)for(const shape of T[n]){
 const G=treeGraph(shape), F=edges(G,"F");
 if(!cycle(G.n,F,4)&&!cycle(G.n,F,8)){
   const L=route(G.n,F,0,G.leaves[0]),R=route(G.n,F,0,G.leaves.at(-1)),
         B=route(G.n,F,G.leaves[0],G.leaves.at(-1));
   safe.push({shape,L,R,B});
 }
 if(n===1)continue;
 shapes++;const H=treeGraph(shape), E=edges(H,"H");
 for(let i=0;i<E.length;i++){
   const X=E.filter((_,j)=>j!==i);
   if(!(cycle(H.n,X,4)||cycle(H.n,X,8)))throw {shape,i,E};
   cuts++;if(i>=H.E.length+1)outer++;else inner++;if(H.n===4)k4++;
 }
}
const exceptions=[];
const A=[],B=[[],[]],C=[B,B], K=[A,B,C];
for(let x=0;x<3;x++)for(let y=x;y<3;y++)for(let z=y;z<3;z++){
 const G=treeGraph([K[x],K[y],K[z]]), E=G.E.slice();
 for(let i=0;i<G.leaves.length;i++)E.push([G.leaves[i],G.leaves[(i+1)%G.leaves.length]]);
 const X=E.filter(e=>!e.includes(0)), found=[4,8,16].filter(l=>cycle(G.n,X,l));
 if(!found.length)exceptions.push({types:[x,y,z],order:G.n});
}
printResult({shapes,cuts,outer,inner,k4,safe,exceptions});

