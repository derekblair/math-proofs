
const E=[];
function chain(a,b,n,label){let x=a;for(let i=1;i<=n;i++){let y=i===n?b:label+i;E.push([x,y]);x=y;}}
for(let n of [2,3])chain("a","x",n,"L"+n+"-");
for(let n of [5,6,7])chain("b","y",n,"U"+n+"-");
E.push(["s","a"],["s","b"],["t","x"],["t","y"]);
const power=n=>n>=4&&Number.isInteger(Math.log2(n));
const paths=(Q,a,b)=>{
 let res=[];const dfs=(x,S)=>{if(x===b){res.push(S);return}for(const e of Q)if(e.includes(x)){
 const y=e.find(u=>u!==x);if(!S.includes(y))dfs(y,[...S,y]);
 }};dfs(a,[a]);return res;
};
const cycs=Q=>[...new Set(Q.flatMap(([a,b],i)=>paths(Q.filter((_,j)=>i!==j),a,b).map(S=>S.length)))].sort((a,b)=>a-b);
const hC=cycs(E),gC=cycs([...E,["c","s"],["c","t"]]);
if(gC.some(power))throw gC;
const pure=paths(E,"s","t"), S=[...new Set(pure.map(p=>p.length-1))].sort((a,b)=>a-b);
for(let d=0;d<3;d++)if(!S.some(a=>S.some(b=>power(a+b+d))))throw d;
for(let u of ["s","t"]){
 const pp=u==="s"?pure:pure.map(x=>x.slice().reverse());
 for(const e of E.filter(e=>e.includes(u))){const w=e.find(x=>x!==u);
 if(!pp.some(p=>p[1]===w&&power(p.length-1))||!pp.some(p=>p[1]===w&&power(p.length-2)))throw [u,w];}
}
const R=E.filter(e=>!e.includes("s")&&!e.includes("t"));
const alt=[];
for(const [a,x,b,y] of [["a","x","b","y"],["b","y","a","x"],["a","y","b","x"],["b","x","a","y"]]){
 let case1=paths(R,a,x).some(p=>power(p.length)),
     case2=paths(R,b,y).some(p=>power(p.length-1)),
     case3=[[a,b,x,y],[a,y,x,b]].some(([v,w,u,z])=>paths(R,v,w).some(p=>paths(R,u,z).some(q=>!p.some(r=>q.includes(r))&&power(p.length+q.length-1))));
 if(!(case1||case2||case3))throw [a,x,b,y];alt.push([case1,case2,case3]);
}
const H=[...new Set(E.flat())];
const stubs=H.filter(v=>v!=="s"&&v!=="t"&&E.filter(e=>e.includes(v)).length===2).length;
console.log({order:H.length,S,hC,gC,stubs,alt});

