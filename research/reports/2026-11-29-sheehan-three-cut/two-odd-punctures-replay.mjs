import assert from "node:assert/strict";
const key=(a,b)=>a<b?a+','+b:b+','+a;
let rng=0x7ae80a1d;
const rnd=m=>((rng=(Math.imul(1664525,rng)+1013904223)>>>0)>>>8)%m;
const mod=(a,n)=>(a+n)%n;
function cyclicEdgeSet(w){return new Set(w.map((v,i)=>key(v,w[(i+1)%w.length])));}
function bye(w,u,phase=0){
 let r=w;
 if(u!==null){const i=w.indexOf(u);assert(i>=0);r=w.slice(i+1).concat(w.slice(0,i));}
 else if(phase)r=w.slice(1).concat(w.slice(0,1));
 assert.equal(r.length%2,0);
 return Array.from({length:r.length/2},(_,i)=>[r[2*i],r[2*i+1]]);
}
function enumWitness(n,u,v,M,stop=Infinity){
 const keep=Array.from({length:n},(_,i)=>i).filter(i=>i!==u&&i!==v), alive=i=>i!==u&&i!==v;
 const H=keep.map((a,i)=>[a,keep[(i+1)%keep.length]]);
 const capU=[mod(u-1,n),mod(u+1,n)],capV=[mod(v-1,n),mod(v+1,n)];
 const cap1=H.findIndex(e=>key(...e)===key(...capU)), cap2=H.findIndex(e=>key(...e)===key(...capV));
 assert(cap1>=0&&cap2>=0&&cap1!==cap2);
 assert.equal(new Set(M.flat()).size,n-2);
 const es=H.concat(M), adj=Array.from({length:n},()=>[]);
 es.forEach(([a,b],i)=>{adj[a].push([b,i]);adj[b].push([a,i]);});
 assert(keep.every(v=>adj[v].length===3));
 const [a,b]=capU,path=[a,b], flags=[cap1];
 let many=0, one=0,states=0,alt=null;
 function dfs(used,hit){
  if(many>=stop)return;
  states++; const w=path.at(-1);
  if(path.length===n-2){
   for(const [x,e] of adj[w])if(x===a&&(e!==cap1)){
    if(hit||e===cap2){many++;if(many===2)alt={path:path.slice(),flags:flags.concat(e),cap1,cap2,es};}
    else one++;
   }
   return;
  }
  for(const [x,e] of adj[w])if(!(used>>BigInt(x)&1n)){
   path.push(x);flags.push(e);dfs(used|(1n<<BigInt(x)),hit||e===cap2);flags.pop();path.pop();
  }
 }
 dfs((1n<<BigInt(a))|(1n<<BigInt(b)),false);
 assert(many>=1);
 if(many<stop)assert.equal((many+one)%2,0);
 return {many,one,states,alt};
}
function checkPairing(n,cycles,wantAll=true){
 const odd=cycles.filter(c=>c.length%2),even=cycles.filter(c=>!(c.length%2)),stats={modes:0,states:0,unique:0,partialOdd:0,adjacent:0,counts:{}};
 assert.equal(odd.length,2);
 let success=null; 
 for(const u of odd[0])for(const v of odd[1]){
  if(mod(u-v,n)===1||mod(v-u,n)===1){stats.adjacent++;continue;}
  for(let mask=0;mask<(1<<even.length);mask++){
   const M=bye(odd[0],u).concat(bye(odd[1],v),...even.map((w,i)=>bye(w,null,mask>>i&1)));
   const t=enumWitness(n,u,v,M,wantAll?Infinity:2);
   stats.modes++;stats.states+=t.states;stats.unique+=t.many===1;stats.partialOdd+=t.one%2;stats.counts[t.many]=(stats.counts[t.many]||0)+1;
   if(t.many>1){if(!success)success={u,v,mask};if(!wantAll)return {stats,success};}
  }
 }
 return {stats,success};
}
const fixed=[[1,7,16,3,17,14],[2,10,8],[9,5,11,4,12,0],[6,15,13]];
const r=checkPairing(18,fixed);
console.log(JSON.stringify({prior:r}));
let trials=0,totalModes=0,totalStates=0,fail=null,passed=0,skippedAdjacent=0,failed=0;
outer:for(let n=10;n<=24;n+=2)for(let k=0;k<7000;k++){
 let rem=n,sz=[];
 const [a,b]=[3+2*rnd(Math.floor((n-8)/2)+1),3];
 let first=Math.min(n-7,a);if(first%2===0)first--;
 const second=3+2*rnd(Math.floor((n-first-7)/2)+1);
 sz=[first,second];rem=n-first-second;if(rem<4||rem%2)continue;
 while(rem){const l=rem>=8&&rnd(2)?4:rem;sz.push(l);rem-=l;}
 const vals=Array.from({length:n},(_,i)=>i),cc=[];
 for(let i=n-1;i>0;i--){let j=rnd(i+1);[vals[i],vals[j]]=[vals[j],vals[i]];}
 let ct=0;for(const len of sz){cc.push(vals.slice(ct,ct+len));ct+=len;}
 if(cc.some(w=>w.some((u,i)=>mod(u-w[(i+1)%w.length],n)===1||mod(w[(i+1)%w.length]-u,n)===1)))continue;
 if(cc[0].some(u=>cc[1].some(v=>mod(u-v,n)===1||mod(v-u,n)===1))){skippedAdjacent++;continue;}
 trials++;const q=checkPairing(n,cc,false);totalModes+=q.stats.modes;totalStates+=q.stats.states;
 if(q.success){passed++;continue;}
 failed++;
 if(!fail){
  const full=checkPairing(n,cc);assert(!full.success&&full.stats.unique===full.stats.modes);
  const G=new Set(Array.from({length:n},(_,i)=>key(i,(i+1)%n)));
  for(const w of cc)for(const e of cyclicEdgeSet(w))G.add(e);
  function df(w,S){
   if(!S.length)return G.has(key(w.at(-1),w[0]))&&w[1]<w.at(-1)&&w.some((u,i)=>u!==i)?w:null;
   for(const u of S)if(G.has(key(u,w.at(-1)))){const h=df([...w,u],S.filter(x=>x!==u));if(h)return h;}
   return null;
  }
  const alt=df([0],Array.from({length:n-1},(_,i)=>i+1));assert(alt);
  fail={n,cc,full,alt};
 }
 if(trials>=500)break outer;
}
console.log(JSON.stringify({trials,skippedAdjacent,totalModes,totalStates,failed,passed,fail}));

let shapedTrials=0,shapedModes=0,shapedFail=null,shapedPassed=0;
for(let n=12;n<=32&&!shapedFail;n+=2)for(let z=0;z<4000&&!shapedFail;z++){
 const parity=z%3!==0?0:1;
 const side=Array.from({length:n/2},(_,i)=>2*i+parity);
 const all=Array.from({length:n},(_,i)=>i);
 for(let i=side.length-1;i>0;i--){const j=rnd(i+1);[side[i],side[j]]=[side[j],side[i]];}
 const cc=[side.slice(0,3),side.slice(3,6)];
 const rem=all.filter(x=>!side.slice(0,6).includes(x));
 for(let i=rem.length-1;i>0;i--){const j=rnd(i+1);[rem[i],rem[j]]=[rem[j],rem[i]];}
 if(rem.some((u,i)=>Math.abs(u-rem[(i+1)%rem.length])===1||Math.abs(u-rem[(i+1)%rem.length])===n-1))continue;
 cc.push(rem);shapedTrials++;
 const q=checkPairing(n,cc,false);shapedModes+=q.stats.modes;
 if(q.success){shapedPassed++;continue;}
 const full=checkPairing(n,cc);
 assert(full.stats.modes===18&&full.stats.unique===18);
 const G=new Set(Array.from({length:n},(_,i)=>key(i,(i+1)%n)));
 for(const w of cc)for(const e of cyclicEdgeSet(w))G.add(e);
 function df(w,S){
  if(!S.length)return G.has(key(w.at(-1),w[0]))&&w[1]<w.at(-1)&&w.some((u,i)=>u!==i)?w:null;
  for(const u of S)if(G.has(key(u,w.at(-1)))){const h=df([...w,u],S.filter(x=>x!==u));if(h)return h;}
  return null;
 }
 const alt=df([0],Array.from({length:n-1},(_,i)=>i+1));assert(alt);
 shapedFail={cc,n,full,alt};
}
console.log(JSON.stringify({shapedTrials,shapedModes,shapedPassed,shapedFail}));

function phaseParity(n,cc) {
 const E=cc.slice(2),data=[];
 for(let p=0;p<1<<E.length;p++){
   let odd=0,total=0,all=0;
   for(const u of cc[0])for(const v of cc[1]){
    const r=enumWitness(n,u,v,bye(cc[0],u).concat(bye(cc[1],v),...E.map((w,i)=>bye(w,null,p>>i&1))));
    odd+=r.many%2;total+=r.many;all++;
   }
   data.push({odd,total,all});
 }
 return data;
}
console.log(JSON.stringify({priorParity:phaseParity(18,[fixed[1],fixed[3],fixed[0],fixed[2]])}));
let hist={},bothOdd=null,allOdd=null,onePhaseAllOdd=null,touched=0;
const A=[0,2,4],B=[6,8,10],vals=[1,3,5,7,9,11];
function perm(a){if(!a.length)return [[]];return a.flatMap((v,i)=>perm(a.filter((_,j)=>j!==i)).map(w=>[v,...w]));}
for(const q of perm(vals.slice(1))){
 const W=[vals[0],...q];if(W[1]>W.at(-1))continue;
 const d=phaseParity(12,[A,B,W]),k=d.map(x=>x.odd).join(',');
 hist[k]=(hist[k]||0)+1;
 if(!bothOdd&&d.every(x=>x.odd%2))bothOdd={W,d};
 if(!onePhaseAllOdd&&d.some(x=>x.odd===9))onePhaseAllOdd={W,d};
 if(!allOdd&&d.every(x=>x.odd===9))allOdd={W,d};touched++;
}
console.log(JSON.stringify({touched,hist,bothOdd,allOdd,onePhaseAllOdd}));

function routes(n,c,u,v,p){
 const odd=c.filter(w=>w.length%2),evens=c.filter(w=>!(w.length%2));
 assert(odd[0].length===3&&odd[1].length===3);
 const M=bye(odd[0],u).concat(bye(odd[1],v),...evens.map((w,i)=>bye(w,null,p>>i&1)));
 const S=Array.from({length:n},(_,i)=>i).filter(i=>i!==u&&i!==v);
 const E=S.map((a,i)=>[a,S[(i+1)%S.length]]).concat(M);
 const r= [u,v].map(a=>E.findIndex(e=>key(...e)===key(mod(a-1,n),mod(a+1,n))));
 const b=[S.length,S.length+1]; 
 const adj=Array.from({length:n},()=>[]);E.forEach(([a,b],i)=>{adj[a].push([b,i]);adj[b].push([a,i]);});
 const start=S[0],path=[start],et=[];
 let h=0, hist=Array(16).fill(0),cert=null, alt=null;
 const G=new Set(Array.from({length:n},(_,i)=>key(i,(i+1)%n)));
 for(const cc of c)for(const z of cyclicEdgeSet(cc))G.add(z);
 function dfs(left){
  if(!left.length){
    for(const [a,id] of adj[path.at(-1)])if(a===start&&et[0]<id){
     h++; const used=new Set(et.concat(id));let mask=0;
     [r[0],b[0],r[1],b[1]].forEach((x,i)=>{if(used.has(x))mask|=1<<i;});
     hist[mask]++;
     if((mask&3)&&(mask&12)){
      const result=[];
      path.forEach((x,i)=>{
        result.push(x);const eid=et.concat(id)[i];
        if(eid===r[0]||(!used.has(r[0])&&eid===b[0]))result.push(u);
        if(eid===r[1]||(!used.has(r[1])&&eid===b[1]))result.push(v);
      });
      assert.equal(result.length,n);assert.equal(new Set(result).size,n);
      assert([...cyclicEdgeSet(result)].every(a=>G.has(a)));
      if((mask&5)!==5&&!alt){alt=result;cert={path:path.slice(),mask};}
     }
    }
    return;
  }
  for(const [x,id] of adj[path.at(-1)])if(left.includes(x)){
   path.push(x);et.push(id);dfs(left.filter(a=>a!==x));et.pop();path.pop();
  }
 }
 dfs(S.slice(1));
 const both=hist.reduce((a,b,i)=>a+((i&5)===5?b:0),0), near=[1,4].map((j,k)=>hist.reduce((a,b,i)=>a+((i&j)&&!(i&(k?3:12))?b:0),0)), good=hist.reduce((a,b,i)=>a+((i&3)&&(i&12)?b:0),0);
 return {h,both,near,good,cert,alt,hist};
}
let exclusive=null,notAll=null,pc=0,strong=0,border=0;
for(const U of [[fixed[1],fixed[3],fixed[0],fixed[2]],[A,B,[1,3,5,7,9,11]]]){
 const n=U.flat().length;
 for(const u of U[0])for(const v of U[1])for(let p=0;p<1<<(U.length-2);p++){
  const R=routes(n,U,u,v,p);pc++;
  if(R.both===1){border++; if(R.good>1){strong++;if(!exclusive)exclusive={n,U,u,v,p,R};}}
  if((R.near[0]||R.near[1])&&!notAll)notAll={n,U,u,v,p,R};
 }
}
console.log(JSON.stringify({pc,strong,border,exclusive,notAll}));
