
const mask=m=>m.reduce((s,x,i)=>i<3&&x>=0?s|(1<<i):s,0);
const key=m=>String.fromCharCode(...m.map(x=>x+1));
const unkey=s=>Array.from(s,x=>x.charCodeAt(0)-1);
const innerEdges=[[0,3],[1,4],[2,5],[3,4],[3,5],[4,5]];
const lc=new Map,tc=new Map;
function local(inM,e,f){
 const id=[inM,e,f].join(",");
 if(lc.has(id))return lc.get(id);
 const out=[];
 for(let x=0;x<64;x++)for(let om=0;om<8;om++){
   const deg=Array(6).fill(0),edges=[];
   for(let i=0;i<3;i++){if(inM>>i&1){deg[i]++;edges.push([i,8+i]);}if(om>>i&1){deg[i]++;edges.push([14+i,8+i]);}}
   if(e>=0){deg[e]++;edges.push([6,8+e]);}
   if(f>=0){deg[f]++;edges.push([7,8+f]);}
   for(let i=0;i<6;i++)if(x>>i&1){
     const [u,v]=innerEdges[i];deg[u]++;deg[v]++;edges.push([8+u,8+v]);
   }
   if(deg.every(d=>d===2))out.push({om,edges,x});
 }
 lc.set(id,out);return out;
}
function trans(sk,e,f){
 const id=sk+":"+e+":"+f;if(tc.has(id))return tc.get(id);
 const t=unkey(sk),r=[];
 for(const {om,edges,x} of local(mask(t),e,f)){
   const P=Array.from({length:17},(_,i)=>i),F=a=>{while(a!==P[a])a=P[a];return a;};
   const join=(u,v)=>{const a=F(u),b=F(v);if(a===b)return false;P[a]=b;return true;};
   for(let i=0;i<8;i++)if(t[i]>i)join(i,t[i]);
   if(!edges.every(([u,v])=>join(u,v)))continue;
   const roots=new Map,m=Array(8).fill(-1);
   for(let i=0;i<8;i++){
     const on=i<3?!!(om>>i&1):t[i]>=0||(i===6&&e>=0)||(i===7&&f>=0);
     if(!on)continue;
     const rr=F(i<3?i+14:i);
     if(roots.has(rr)){const j=roots.get(rr);if(m[j]>=0)throw Error("three open ends");m[j]=i;m[i]=j;}
     else roots.set(rr,i);
   }
   if([...roots.values()].some(i=>m[i]<0))throw Error("singleton");
   r.push([key(m),om,x]);
 }
 tc.set(id,r);return r;
}
function start(s){
 const m=Array(8).fill(-1);
 for(let r=0;r<3;r++)if(s>>r&1){const j=(r+1)%3;m[j]=3+r;m[3+r]=j;}
 return key(m);
}
function closure(sk,s){
 const m=unkey(sk);if(mask(m)!==s)return false;
 let p=6,seen=0;
 for(;;){
   const z=m[p];
   if(z===7)return seen===s;
   if(z<0||z>=6)return false;
   const r=z%3;
   if(seen>>r&1)return false;
   seen|=1<<r;p=z<3?z+3:z-3;
 }
}
function advanceList(X,e=-1,f=-1){
 const M=new Set;
 for(const x of X)for(const [y] of trans(x,e,f))M.add(y);
 return [...M].sort();
}
function pack(X){return X.join("");}
function orbit(init){
 let S=init,R=[],D=new Map;
 while(true){
   const k=pack(S),j=D.get(k);
   if(j!==undefined)return {pre:j,per:R.length-j,sets:R};
   D.set(k,R.length);R.push(S);S=advanceList(S);
   if(R.length>120)throw Error("long orbit");
 }
}
function at(O,t){return O.sets[t<O.pre?t:O.pre+(t-O.pre)%O.per];}
function accept(o,s,t){return at(o,t).some(x=>closure(x,s))}
function plan(){
 const O=[];
 for(let e of [0,3])for(let f=0;f<6;f++){
   const same=Array.from({length:8},(_,s)=>orbit(advanceList([start(s)],e,f)));
   const pre=Array.from({length:8},(_,s)=>orbit(advanceList([start(s)],e,-1)));
   const post=pre.map((p,s)=>p.sets.map(x=>orbit(advanceList(x,-1,f))));
   O.push({e,f,same,pre,post});
 }
 return {O,states:tc.size,locals:lc.size};
}
function allows(T,k,d){
 if(d===0)return T.e!==T.f&&T.same.some((x,s)=>accept(x,s,k-1));
 const p=d-1,t=k-d-1;
 return T.pre.some((o,s)=>{
   const j=p<o.pre?p:o.pre+(p-o.pre)%o.per;
   return accept(T.post[s][j],s,t);
 });
}
function audit(){
 const {O,states,locals}=plan(),fail=[],byK=[];
 let maxPre=0,perSet=new Set,compared=0,different=0;
 for(const T of O)for(const o of [...T.same,...T.pre,...T.post.flat()]){
   maxPre=Math.max(maxPre,o.pre);perSet.add(o.per);
 }
 for(let k=1;k<=60;k++)for(let d=0;d<k;d++)for(const T of O){
   if(d===0&&T.e===T.f)continue;
   const actual=allows(T,k,d),target=!(k%2===0&&d%2===0&&T.e<3&&T.f<3);
   compared++;if(target!==actual){different++;fail.push({k,d,e:T.e,f:T.f,actual,target});}
 }
 return {states,locals,maxPre,periods:[...perSet],compared,different,fail:fail.slice(0,200),small:[1,2,3,4,5,6].map(k=>[k,fail.filter(x=>x.k===k)])};
}


const PUMP_PERIOD=4;
const fourColumns=[null,[[7,30],[2,45],[7,45],[1,30]],[[7,45],[1,30],[7,30],[2,45]],[[5,30],[3,30],[5,30],[3,30]],[[7,51],[1,30],[7,30],[4,51]],[[3,30],[5,30],[3,30],[5,30]],[[3,45],[5,30],[3,30],[6,45]],null];
function twoLoop(sk){return fourColumns[mask(unkey(sk))];}
function template(k,d,e,f,req){
 for(let s=0;s<8;s++){
   let D=new Map([["0"+start(s),{s:start(s),flags:0,word:[],p:[]}]]);
   for(let i=0;i<=k;i++){
     const gap=i===0?-1:d===0?0:i<=d?0:1;
     const E=new Map;
     for(let a of D.values()){
       if(gap>=0&&(req>>gap&1)&&!(a.flags>>gap&1)){
         const loop=twoLoop(a.s);
         if(loop){a={...a,flags:a.flags|1<<gap,p:[...a.p,{gap,at:i,loop}]};}
       }
       E.set(a.flags+a.s,a);
     }
     if(i===k){
       for(const a of E.values())if((a.flags&req)===req&&closure(a.s,s))return {k,d,e,f,s,base:a.word,pumps:a.p};
     }else{
       D=new Map;
       for(const a of E.values())for(const [b,out,x] of trans(a.s,i===0?e:-1,i===d?f:-1)){
         const h=a.flags+b;if(!D.has(h))D.set(h,{...a,s:b,word:[...a.word,[out,x]]});
       }
     }
   }
 }
 return null;
}
function materialize(t,reps){
 const word=[];
 for(let i=0;i<=t.base.length;i++){
   for(const p of t.pumps)if(p.at===i)for(let j=0;j<reps[p.gap];j++)word.push(...p.loop);
   if(i<t.base.length)word.push(t.base[i]);
 }
 const d=t.d===0?0:t.d+PUMP_PERIOD*reps[0];
 return {word,d};
}
function valid(t,rep){
 const {word,d}=materialize(t,rep),k=word.length;
 const n=6*k,A=Array.from({length:n},()=>[]);
 const link=(x,y)=>{A[x].push(y);A[y].push(x);};
 const x=(j,r)=>(r%3)*k+j+ +(r>=3)*3*k;
 for(let j=0;j<k;j++){
   const [q,z]=word[j];
   for(let r=0;r<3;r++)if(q>>r&1){
     const a=x(j,r),b=j+1<k?x(j+1,r):x(0,(r+1)%3);
     if(!((a+1)%(3*k)===b))throw Error("bad literal seam");
     link(a,b);
   }
   for(let p=0;p<6;p++)if(z>>p&1){
     const [f,g]=innerEdges[p],a=x(j,f),b=x(j,g);
     if(!((b===a+3*k)|| (a>=3*k&&b>=3*k&&((a-b+3*k)%(3*k)===k||(b-a+3*k)%(3*k)===k))))throw Error("bad literal inside");
     link(a,b);
   }
 }
 const start=x(0,t.e),end=x(d,t.f);
 if(start===end)return false;
 if(!A.every((es,v)=>es.length===1+ +(v!==start&&v!==end)&&new Set(es).size===es.length))return false;
 const found=new Set([start]), todo=[start];
 while(todo.length)for(const u of A[todo.pop()])if(!found.has(u)){found.add(u);todo.push(u);}
 return found.size===n;
}
function pumpAudit(B=5){
 const records=[],missing=[];let words=0;
 const range=Array.from({length:B+PUMP_PERIOD},(_,i)=>i);
 function test(k,d,e,f,req){
   if((d===0&&e===f)||(k%2===0&&d%2===0&&e<3&&f<3))return;
   const T=template(k,d,e,f,req);
   if(!T){missing.push({k,d,e,f,req});return;}
   for(let a=0;a<=(req&1?3:0);a++)for(let b=0;b<=(req&2?3:0);b++){if(!valid(T,[a,b]))throw Error(JSON.stringify([T,a,b]));words++;}
   records.push(T);
 }
 for(const e of [0,3])for(let f=0;f<6;f++){
   for(const x of range)test(x+1,0,e,f,+(x>=B));
   for(const p of range)for(const q of range)test(p+q+2,p+1,e,f,+(p>=B)+2* +(q>=B));
 }
 return {B,count:records.length,words,missing,records};
}

const w=pumpAudit(1);
if(w.missing.length)throw Error(JSON.stringify(w.missing));
const rec=w.records.map(t=>[t.k,t.d,t.e,t.f,t.base.map(([a,b])=>64*a+b),t.pumps.find(q=>q.gap===0)?.at??0,t.pumps.find(q=>q.gap===1)?.at??0]);
console.log(JSON.stringify({gadgets:fourColumns.map(g=>g?.map(([a,b])=>64*a+b)??[]),records:rec}));
