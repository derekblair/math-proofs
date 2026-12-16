
const edges=[];
function chain(start,end,length,tag){
 let x=start;
 for(let i=1;i<=length;i++){const y=i===length?end:tag+i;edges.push([x,y]);x=y;}
}
chain("a","x",2,"AX");chain("x","y",10,"XY");chain("y","b",4,"YB");chain("b","a",4,"BA");
for(const [a,b] of [["x","c"],["y","c"],["u","a"],["u","b"],["u","c"]])edges.push([a,b]);
const power=n=>n>=4&&Number.isInteger(Math.log2(n));
const remove=(E,a)=>E.filter(e=>!e.includes(a));
function allpaths(E,a,b){
 let p=[];const dfs=(v,S)=>{if(v===b){p.push(S);return}
 for(let e of E){if(!e.includes(v))continue;const z=e[0]===v?e[1]:e[0];
 if(!S.includes(z))dfs(z,[...S,z]);}
 };dfs(a,[a]);return p;
}
function lengths(E){
 return [...new Set(E.flatMap(([a,b],i)=>allpaths(E.filter((_,j)=>j!==i),a,b).map(p=>p.length)))].sort((a,b)=>a-b);
}
const H=remove(edges,"u");
const L=lengths(edges);if(L.some(power))throw L;
const mixedA=allpaths(remove(H,"b"),"a","c").map(p=>p.length-1);
const mixedB=allpaths(remove(H,"a"),"b","c").map(p=>p.length-1);
if(!mixedA.some(n=>power(n+1))||!mixedB.some(n=>power(n+1)))throw [mixedA,mixedB];
const J=remove(H,"c");
let repairs=[];
for(const pair of [[["a","b"],["x","y"]],[["a","x"],["b","y"]],[["a","y"],["b","x"]]]){
 const F=[...J,...pair];const D=lengths(F).filter(power);if(D.length===0)throw pair;
 repairs.push(D);
}
const pure=allpaths(J,"a","b");
for(const [s,t] of [["a","b"],["b","a"]]){
 const X=s==="a"?pure:pure.map(p=>p.slice().reverse());
 for(const e of J.filter(e=>e.includes(s))){
 const z=e.find(x=>x!==s);
 if(!X.some(p=>p[1]===z&&power(p.length-1)))throw [s,t,e];
 }
}
const verts=[...new Set(H.flat())];
const color=new Map([["a",0]]);const stack=["a"];
while(stack.length){const s=stack.pop();for(const e of H.filter(e=>e.includes(s))){
 const z=e.find(x=>x!==s),c=1-color.get(s);if(color.has(z)&&color.get(z)!==c)throw e;
 if(!color.has(z)){color.set(z,c);stack.push(z);}
}}
const stubs=[0,0];for(const v of verts){stubs[color.get(v)]+=3-edges.filter(e=>e.includes(v)).length;}
console.log({n:new Set(edges.flat()).size,cycleLengths:L,mixedA,mixedB,deleteCMatchings:repairs,pure:pure.map(p=>p.length-1),stubs});
