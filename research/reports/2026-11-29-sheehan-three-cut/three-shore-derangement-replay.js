
const V=[...Array(18).keys()], K=[0,1,2], seq=i=>[...Array(5).keys()].map(j=>3+5*i+j), edge=(a,b)=>a<b?[a,b]:[b,a];
const path=p=>p.slice(1).map((v,i)=>edge(p[i],v)), ring=p=>path(p.concat(p[0]));
const H=ring(K.flatMap(i=>[i,...seq(i)]));
const B=K.flatMap(i=>{let v=seq(i);return ring([v[0],v[2],v[4]]).concat(path([(i+1)%3,v[1],v[3],(i+2)%3]));});
const G=H.concat(B), key=e=>e.join(","), E=new Set(G.map(key));
if(E.size!==36||V.some(i=>G.filter(e=>e.includes(i)).length!==4)) throw Error("not simple quartic");
function cc(T,blocked){const seen=new Set(), C=[];for(let v of T)if(!blocked.has(v)&&!seen.has(v)){
 const q=new Set([v]);for(let a of q)for(let e of G)if(e.includes(a)){let b=e.find(v=>v!==a);if(!blocked.has(b))q.add(b);}
 for(let a of q)seen.add(a);C.push([...q]);
}return C;}
for(let a of V)for(let b of V)if(a<b&&cc(V,new Set([a,b])).length!==1)throw Error("not 3-connected");
if(cc(V,new Set(K)).length!==3)throw Error("not a 3-shore cut");
const paths=K.map(i=>{let a=seq(i);return [a[1],a[0],a[2],a[4],a[3]];});
const alt=K.flatMap(j=>[j,...paths[(j+2)%3]]);
if(new Set(alt).size!==18||!ring(alt).every(e=>E.has(key(e)))||alt.join()===K.flatMap(i=>[i,...seq(i)]).join())throw Error("bad graft");
const a=seq(0), W=G.filter(([x,y])=>a.includes(x)&&a.includes(y));
const p=18,q=19, tags=W.map((e,j)=>({e,j}));
for(let e of [[p,a[4]],[p,a[1]],[q,a[0]],[q,a[3]],[p,q],[p,q]])tags.push({e,j:tags.length});
function capPath(P,J){let u=P.at(-1);if(P.length===7){const e=tags.find(t=>t.e.includes(u)&&t.e.includes(q)&&!J.includes(t.j));return e?[[P,J.concat(e.j)]]:[];}
 return tags.flatMap(t=>{
  if(!t.e.includes(u)||J.includes(t.j))return [];
  let v=t.e.find(a=>a!==u);return P.includes(v)?[]:capPath([...P,v],[...J,t.j]);});
}
const cps=capPath([q,p],[12]); // ordering fixes red p-q label 12 to begin
if(tags[12].e.join()!==[p,q].join()||!cps.some(([P,J])=>J.includes(9)&&J.includes(11)))throw Error("blue transfer missing");
console.log({alt,capsThroughProtected:cps.length,twoVertexDeletions:153});
