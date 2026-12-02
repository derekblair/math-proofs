
const k=7,n=3*k,R=n=>[...Array(n).keys()],V=R(n), key=(a,b)=>Math.min(a,b)+","+Math.max(a,b), T=R(k).map(j=>[j,j+k,j+2*k]);
const U=[],S=new Set();function choose(j){if(j===k)return true;for(let v of T[j])if(!S.has((v+n-1)%n)&&!S.has((v+1)%n)){S.add(v);U.push(v);if(choose(j+1))return true;U.pop();S.delete(v);}return false;}if(!choose(0))throw Error("no S");
const a=V.map(v=>[(v+n-1)%n,(v+1)%n]), art=new Map();
for(let j=0;j<k;j++)for(let v of T[j])if(v!==U[j]){a[v].push(U[j]);a[U[j]].push(v);art.set(key(v,U[j]),j);}
const ring=P=>P.map((v,i)=>[v,P[(i+1)%P.length]]), forced=ring(V).filter(([u,v])=>!S.has(u)&&!S.has(v));
const Fk=new Set(forced.map(([u,v])=>key(u,v)));
function walk(P){
 if(P.length===n){
  if(!a[P.at(-1)].includes(0))return;
  const e=ring(P), ek=new Set(e.map(([u,v])=>key(u,v)));
  if(forced.some(([u,v])=>!ek.has(key(u,v))))return;
  if(![...S].some(u=>e.filter(([v,w])=>(v===u||w===u)&&art.has(key(v,w))).length===1))return;
  return P;
 }
 const u=P.at(-1);
 const prev=P.at(-2), needed=a[u].filter(v=>v!==prev&&Fk.has(key(u,v)));
 for(let v of a[u])if(!P.includes(v)&&(u===0||!needed.length||needed.includes(v))){let Q=walk(P.concat(v));if(Q)return Q;}
}
const c=walk([0]);if(!c)throw Error("no contraction alternate");
const dual=new Map();
for(let j=0;j<k;j++)if(ring(c).filter(([u,v])=>(u===U[j]||v===U[j])&&art.has(key(u,v))).length===2)dual.set(U[j],n+j);
const Z=c.flatMap((u,i)=>{
 let v=c[(i+1)%n],j=art.get(key(u,v)), w=dual.get(u)??u;
 return j!==undefined&&!dual.has(u)&&!dual.has(v)?[w,n+j]:[w];
});
const orig=[...V.map(i=>[i,n+i%k,i]),...ring(V).map(([u,v],i)=>[u,v,n+i])];
const all=new Map(orig.map(([u,v,l])=>[key(u,v),l])), ze=ring(Z), act=new Set(ze.map(([u,v])=>key(u,v))), visits=new Set(Z), ass=new Map(Z.map(x=>[x,[]]));
if(Z.length<=n||visits.size!==Z.length||ze.some(([u,v])=>!all.has(key(u,v))))throw Error("bad parent path");
const holes=T.map((t,j)=>t.filter(w=>w!==U[j]));
const deleted=holes.map(([u,v])=>key(u,v)), ban=new Set(deleted), stop=new Map();
for(let i=0;i<Z.length;i++)if(Z[i]>=n){
 let u=Z[(i+Z.length-1)%Z.length],v=Z[(i+1)%Z.length],j=Z[i]-n;
 if(ban.has(key(u,v)))stop.set(T[j].find(w=>w!==u&&w!==v),Z[i]);
}
for(let [u,v,l] of orig)if(!act.has(key(u,v))){
 let y=stop.get(l);
 if(y===undefined)y=visits.has(u)?u:visits.has(v)?v:undefined;
 if(y===undefined)throw Error("not dominating");ass.get(y).push(l);
}
const J=ze.flatMap(([u,v])=>[...ass.get(u),all.get(key(u,v))]), HH=V.flatMap(v=>[v,n+v]);
const valleyBan=new Set([key(n+13,n+14),key(n+16,n+17)]);
const LG=ring(HH).concat(ring(R(n).map(i=>n+i)).filter(([u,v])=>!valleyBan.has(key(u,v))),[[n+14,n+16],[n+17,n+13]],T.flatMap(ring).filter(([u,v])=>!ban.has(key(u,v))));
for(let x of valleyBan)ban.add(x);
for(let j=0;j<k;j+=2){
 if(j+1<k)LG.push([holes[j][0],holes[j+1][0]],[holes[j][1],holes[j+1][1]]);
 else LG.push(holes[j]);
}
const Q=new Set(LG.map(([u,v])=>key(u,v))), adh=R(2*n).map(v=>LG.filter(e=>e.includes(v)).map(e=>e.find(w=>w!==v)));
if(J.length!==2*n||new Set(J).size!==2*n||ring(J).some(([u,v])=>!Q.has(key(u,v))||ban.has(key(u,v)))||Q.size!==4*n||adh.some(x=>x.length!==4))throw Error("bad line lift");
const comb=S=>S.flatMap((a,i)=>S.slice(i+1).flatMap((b,j)=>S.slice(i+j+2).map(c=>[a,b,c])));
const claws=adh.flatMap((A,v)=>comb(A).filter(t=>!t.some((u,i)=>t.slice(i+1).some(w=>Q.has(key(u,w))))).map(t=>[v,...t]));
let ct=0,cut=null;
for(let t of comb(R(2*n))){let W=new Set([R(2*n).find(v=>!t.includes(v))]);for(let w of W)for(let x of adh[w])if(!t.includes(x))W.add(x);if(W.size!==2*n-3){cut=t;break;}ct++;}
const hcuts=ring(HH), blueCuts=LG.slice(hcuts.length); let low=[];
for(let i=0;i<HH.length;i++)for(let l=2;l<=HH.length-2;l++){let w=new Set(R(l).map(j=>HH[(i+j)%HH.length]));let n=blueCuts.filter(([u,v])=>w.has(u)!==w.has(v)).length;if(n<=2)low.push({i,l,n});}
const bs=new Set(R(2*n)), bcc=[];while(bs.size){let z=new Set([bs.values().next().value]);for(let u of z)for(let e of blueCuts)if(e.includes(u))z.add(e.find(v=>v!==u));for(let u of z)bs.delete(u);bcc.push([...z]);}
for(let mask=1;mask<(1<<bcc.length)-1;mask++){let W=new Set(bcc.flatMap((c,i)=>mask>>i&1?c:[]));if(hcuts.filter(([u,v])=>W.has(u)!==W.has(v)).length<=4)low.push({mask});}
if(low.length)throw Error("nontrivial four-edge cut exists");
console.log({low,blue:bcc.map(x=>x.length),order:2*n,claws:claws.length,oneClaw:claws[0],cut,ct,deleted,selected:U,C:c,parentAlternate:Z,lineAlternate:J});
