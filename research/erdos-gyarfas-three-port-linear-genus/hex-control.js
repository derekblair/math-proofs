const cen=[0,1,2,3,4,5];
function adjacent(i, x,y) { return [cen[i],cen[(i+1)%6], 10+(i+1)%6,y,x,10+i]; }
function boundary(faces){
 const cnt=new Map;for(const f of faces)for(let i=0;i<f.length;i++){
  let e=[f[i],f[(i+1)%f.length]].sort((a,b)=>a-b).join(",");
  cnt.set(e,(cnt.get(e)||0)+1);
 }
 let G={};for(const [e,n] of cnt)if(n===1){let [a,b]=e.split(",").map(Number);(G[a]||=[]).push(b);(G[b]||=[]).push(a);}
 if(Object.values(G).some(e=>e.length!==2))throw G;
 let rims=[], seen=new Set;
 for(let k in G){let s=+k;if(seen.has(s))continue;let l=[s],v=s,p=G[s][0];
 while(p!==s){if(seen.has(p)||l.includes(p))throw {l,p};l.push(p);[v,p]=[p,G[p].find(z=>z!==v)];}
 l.forEach(z=>seen.add(z));rims.push(l);}
 return rims;
}
const fs=[adjacent(0,20,21),adjacent(1,22,23),adjacent(3,24,25)];
const safe=boundary([cen,...fs]);
if(safe.length!==1||safe[0].length!==16)throw safe;
function ann(i,j,L,R){
 const P=[adjacent(i,20,21),adjacent(j,22,23)];
 // An oppositely oriented boundary edge of each neighbor is glued with reversed directions.
 const [a,b]=[P[0][L],P[0][(L+1)%6]], [x,y]=[P[1][R],P[1][(R+1)%6]];
 const U=new Set([cen[i],cen[(i+1)%6],cen[j],cen[(j+1)%6]]);
 if([a,b,x,y].some(v=>U.has(v)))return;
 P[1]=P[1].map(v=>v===x?b:v===y?a:v);
 const rims=boundary([cen,...P]);
 if(rims.length!==2)throw {i,j,L,R,rims};
 return rims.map(z=>z.length).sort((a,b)=>a-b).join(",");
}
let actual={};for(const [i,j] of [[0,3],[1,3]])for(let l=0;l<6;l++)for(let r=0;r<6;r++){
 const S=ann(i,j,l,r); if(S)(actual[i+'-'+j]??=new Set()).add(S);
}
if(safe.length!==1||safe[0].length!==16||new Set(safe[0]).size!==16) throw Error("not a simple C16");
console.log({safe,annularProfiles:Object.fromEntries(Object.entries(actual).map(([k,z])=>[k,[...z].sort()]))});
