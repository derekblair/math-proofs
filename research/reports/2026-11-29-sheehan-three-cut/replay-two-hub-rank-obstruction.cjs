"use strict";
const ck=(x,m)=>{if(!x)throw Error(m)};
const n=12,V=[...Array(n).keys()],R=vCycle(V),F=[7,5,1,11,2,8,3,9,0,10,6,4],B=vCycle(F);
function vCycle(Q){return Q.map((x,i)=>[x,Q[(i+1)%Q.length]]);}
const key=(x,y)=>Math.min(x,y)+":"+Math.max(x,y),e=([x,y])=>key(x,y);
const cap=new Set(["2:3","8:9"]),mods=[
 {R:[[8,9],[2,3]],B:[[8,2],[9,3]]},
 {R:[[10,11],[0,1]],B:[[10,0],[11,1]]},
 {R:[[6,7],[4,5]],B:[[6,4],[7,5]]}];
function comps(N,E,del=[]){
 const ban=new Set(del),A=Array.from({length:N},()=>[]);for(const [x,y]of E)if(!ban.has(x)&&!ban.has(y)){A[x].push(y);A[y].push(x);}
 const todo=[];for(let x=0;x<N;x++)if(!ban.has(x)){ban.add(x);const q=[x];for(let i=0;i<q.length;i++)for(const y of A[q[i]])if(!ban.has(y)){ban.add(y);q.push(y);}todo.push(q);}
 return todo;
}
function degree(N,E){const d=Array(N).fill(0);for(const [x,y]of E){d[x]++;d[y]++;}return d;}
const ham=(N,E)=>E.length===N&&degree(N,E).every(x=>x===2)&&comps(N,E).length===1;
const tree=(N,E)=>E.length===N-1&&comps(N,E).length===1;
const base=R.concat(B);
ck(new Set(base.map(e)).size===24&&ham(12,R)&&ham(12,B),"base");
function orient(E){
 const A=V.map(()=>[]);for(const [x,y]of E){A[x].push(y);A[y].push(x);}
 let q=[0];while(q.length<12){const y=A[q.at(-1)].find(x=>!q.includes(x));ck(y!==undefined,"cycle orient");q.push(y);}
 return new Set(vCycle(q).map(([x,y])=>x+":"+y));
}
const Ks=[1,3,5,7].map(mask=>{
 const T=mods.filter((_,i)=>mask>>i&1),X=new Set(T.flatMap(t=>t.B.map(e)));
 const K=B.filter(x=>!X.has(e(x))).concat(T.flatMap(z=>z.R)), ke=new Set(K.map(e));
 const P=base.filter(x=>!ke.has(e(x)));
 ck(ham(12,K)&&ham(12,P)&&[...cap].every(x=>ke.has(x)),"quartet");
 const cr=orient(P);
 let u=0,v=0;
 B.forEach(([x,y],j)=>{if(ke.has(key(x,y)))return;if(cr.has(x+":"+y))u|=1<<j;else {ck(cr.has(y+":"+x),"edge absent");v|=1<<j;}});
 return {K,P,ke,u,v};
});
const sig=Ks.map(({u,v})=>[Math.max(u,v),Math.min(u,v)]).map(([a,b])=>a===260?[b,a]:[a,b]);
ck(sig.map(x=>x.join(",")).join(";")==="80,0;80,260;1105,0;1105,260","orientation masks");
let localRows=0,localBasis=new Map;
function add(b,x){while(x){const j=31-Math.clz32(x);if(!b.has(j)){b.set(j,x);return;}x^=b.get(j);}}
for(let dir=0;dir<2;dir++)for(let D=1;D<1<<12;D++){
 let m=0;const chosen=B.filter((_,i)=>D>>i&1),cut=new Set(chosen.map(e));
 Ks.forEach(({ke,P,u,v},i)=>{
   const actual=chosen.every(x=>!ke.has(e(x)))&&tree(13,P.filter(x=>!cut.has(e(x))).concat(chosen.map(x=>[12,x[dir?0:1]])));
   const algebra=(D&u)===D||(D&v)===D;ck(actual===algebra,"remote predicate");
   if(actual)m|=1<<i;
 });
 ck(m.toString(2).replaceAll("0","").length%2===0,"quartet parity");
 add(localBasis,m);localRows++;
}
ck(localBasis.size===3,"remote rank");
const cutCaps=E=>E.filter(x=>!cap.has(e(x)));
for(const K of [R,...Ks.map(x=>x.K)]){
 const z=comps(12,cutCaps(K));ck(z.length===2&&z.some(a=>a.includes(8)&&a.includes(3))&&z.some(a=>a.includes(2)&&a.includes(9)),"terminal pairing");
}
const ports=new Set([2,3,8,9]),shore=cutCaps(base);
let localTripleSplit=0;
for(let a=0;a<12;a++)for(let b=a+1;b<12;b++){
 ck(comps(12,shore,[a,b]).length===1,"local double");
 for(let c=b+1;c<12;c++){const q=comps(12,shore,[a,b,c]);localTripleSplit+=+(q.length>1);ck(q.every(z=>z.some(i=>ports.has(i))),"local triple");}
}
const seam=[[8,14],[9,21],[2,20],[3,15]],off=(Z,h)=>Z.map(x=>x.map(q=>q+h));
const join=(P,Q)=>seam.concat(cutCaps(P),off(cutCaps(Q),12));
const red=join(R,R),blue=B.concat(off(B,12)),G=red.concat(blue);
ck(new Set(G.map(e)).size===48&&ham(24,red)&&degree(24,G).every(x=>x===4),"global graph");
let triples=0;for(let x=0;x<24;x++)for(let y=x+1;y<24;y++)for(let z=y+1;z<24;z++){ck(comps(24,G,[x,y,z]).length===1,"global triple");triples++;}
const KK=Ks.flatMap(a=>Ks.map(b=>join(a.K,b.K))),kSet=KK.map(x=>new Set(x.map(e)));
ck(KK.every(K=>ham(24,K))&&new Set(KK.map(x=>x.map(e).sort().join(";"))).size===16,"16 alternates");
const redN=Array.from({length:24},()=>[]),blueN=Array.from({length:24},()=>[]);
for(const [a,b]of red){redN[a].push(b);redN[b].push(a);}
for(const [a,b]of blue){blueN[a].push(b);blueN[b].push(a);}
function literalGood(K,ke,s,r,w,cut){
 const sr=key(s,r),sw=key(s,w),A=ke.has(sr),B=ke.has(sw);
 if(A===B||cut.some(x=>e(x)!==sw&&ke.has(e(x))))return false;
 const t=A?r:w,kill=new Set([sr,...cut.map(e)]),Hcore=K.filter(x=>e(x)!==key(s,t));
 const augmented=G.filter(x=>!kill.has(e(x))).concat([[24,25],[24,r],[24,w]],cut.map(([a,b])=>[25,b]));
 const rt=Hcore.concat([[24,25],[24,t]]),rk=new Set(rt.map(e));
 const d=degree(26,rt);ck(d.every((x,i)=>x===(i===s||i===25?1:2)),"red prescription");
 return tree(26,rt)&&tree(26,augmented.filter(x=>!rk.has(e(x))));
}
let seed=446713;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n;}
let seamRows=0,nonzeroRows=0,rb=new Map;
for(let j=0;j<4096;j++){
 const s=rnd(24),r=redN[s][rnd(2)],w=blueN[s][rnd(2)],sp=key(s,w),b1=+(s>=12);
 const submask=()=>{let m=0;for(const i of [0,2,4,6,8,10])m|=rnd(2)<<i;return m||1<<4;};
 const masks=[submask(),submask()],orient=[rnd(2),rnd(2)];
 const pos=blue.findIndex(z=>e(z)===sp);
 masks[b1]|=1<<(pos%12);orient[b1]=+(blue[pos][1]!==s);
 const cuts=blue.map((p,i)=>orient[+(i>=12)]?[p[1],p[0]]:p).filter((_,i)=>masks[+(i>=12)]>>(i%12)&1);
 ck(literalGood(red,new Set(red.map(e)),s,r,w,cuts),"planted common row");
 let v=0;for(let i=0;i<16;i++)if(literalGood(KK[i],kSet[i],s,r,w,cuts))v|=1<<i;
 if(v)nonzeroRows++;
 add(rb,v);
 ck(v.toString(2).replaceAll("0","").length%2===0,"global quartet parity");
 seamRows+=+(Math.floor(s/12)!==Math.floor(r/12));
}
ck(nonzeroRows>0,"all sampled rows zero");
console.log({sig,localRows,localRank:localBasis.size,localTripleSplit,globalTriples:triples,randomGlobalRows:4096,seamRows,nonzeroRows,randomRank:rb.size});
