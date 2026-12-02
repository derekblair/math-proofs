'use strict';
const assert=require('node:assert/strict');
const catalogue={10:[[208,672,448,896,769,258,517,15,60,90],[336,224,448,896,641,770,519,30,45,120],[240,240,960,960,771,771,15,15,60,60],[240,480,960,896,769,515,7,15,30,60],[720,480,832,896,257,514,7,11,30,45],[208,480,320,896,769,514,519,11,30,120],[336,224,384,960,641,770,11,30,45,56],[368,224,416,960,641,519,11,30,13,56],[208,480,960,640,769,514,7,15,22,60],[208,224,448,896,769,770,519,15,60,120],[80,224,448,768,897,770,519,22,60,120],[80,224,448,832,897,770,15,22,60,56],[112,224,480,832,897,519,15,22,28,56],[96,240,480,832,770,519,15,6,28,56],[720,480,448,640,257,514,7,15,534,297],[592,224,448,768,385,770,7,534,60,169],[624,224,480,832,385,7,15,534,28,137],[616,240,480,385,770,7,7,526,28,145],[616,480,832,385,768,3,7,522,30,149]]};
const ordinary=[[80,96,192,192,129,130,15,60],[112,96,192,192,129,131,15,60],[112,112,192,192,131,131,15,60],[48,144,96,192,67,133,28,42],[40,80,224,193,130,5,14,28],[168,112,224,65,130,7,14,21],[56,112,224,193,131,7,14,28]];
const f9=[[112,224,448,384,385,259,7,30,60],[112,416,192,192,385,3,269,30,82],[112,224,448,320,385,259,15,22,60],[112,224,448,448,385,259,15,30,60]];
const p=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
function components(W,S){
 const plan=[];
 function crawl(start,done){
  if(!start)return done;
  const k=31-Math.clz32(start&-start),b=1<<k,rest=start^b;
  return crawl(rest|(W[k]&S&~(done|b)),done|b);
 }
 for(let R=S;R;){
  const C=crawl(R&-R,0);
  const cost=W.reduce((e,a,i)=>e+(C>>i&1?p(a&C):0),0)/2;
  const n=p(C);
  assert(cost===n-1||cost===n&&n>=4);
  plan.push([n,cost]);R^=C;
 }
 return plan.sort(([a,b],[c,d])=>a-c||b-d);
}
function atlas(f,mode){
 const A=new Map();
 for(const W of catalogue[f]){
  const H=W.reduce((m,w,i)=>m|(p(w)===4?1<<i:0),0);
  function test(S){
   if(W.some((w,i)=>(S>>i&1)&&p(w&S)>2))return;
   const C=components(W,S), key=C.map(x=>x.join(':')).join(',');
   A.set(key,[p(S),C.reduce((s,x)=>s+x[1],0)]);
  }
  if(mode===0){for(let S=H;;S=(S-1)&H){test(S);if(!S)break;}}
  else{
   function choose(R,S){
    if(!R){test(S);return;}
    const bit=R&-R, i=31-Math.clz32(bit),tail=R^bit;
    choose(tail,S);
    if(p(W[i]&S)<=2&&W.every((a,j)=>!(S>>j&1)||!(W[i]>>j&1)||p(a&S)<=1))choose(tail,S|bit);
   }
   choose(H,0);
  }
 }
 return A;
}

const range=n=>Array.from({length:n},(_,i)=>i);
const slots=(W,m)=>range(W.length).filter(i=>m>>i&1);
const high=W=>W.reduce((m,w,i)=>m|(p(w)===4?1<<i:0),0);
const shape=(W,S)=>components(W,S).map(x=>x.join(':')).join(',');
const candidates=atlas(10,0);
assert.equal(candidates.size,18);
assert.deepEqual([...candidates.keys()].sort(), [...atlas(10,1).keys()].sort());
const degNew=2;
const witnessSignatures={};
let highPairs=0;
for(const W of f9){
 const H=high(W), d=W.map(p);
 for(const u of range(W.length)){
  const sig=slots(W,W[u]).map(i=>d[i]).sort().join('');
  (witnessSignatures[d[u]]??=new Set()).add(sig);
  if(d[u]===4)assert.equal(W[u]&H,0);
  for(const v of slots(W,H))if(d[u]===4&&u<v){
   highPairs++;
   const common=slots(W,W[u]&W[v]), lows=common.filter(t=>d[t]===2);
   assert(common.length>=2);
   assert(lows.length<=2);
   if(lows.length===2)assert.equal(common.length,2);
  }
 }
}
assert.equal(highPairs,6);
assert.deepEqual([...witnessSignatures[2]].sort(),['33','44']);
assert.deepEqual([...witnessSignatures[3]].sort(),['234','333','334','344','444']);
assert.deepEqual([...witnessSignatures[4]].sort(),['2233','2333','3333']);

let cycles4=0,cycles5=0;
const cycleParents={4:new Set,5:new Set}, offCounts={4:new Set,5:new Set};
for(const [j,W] of catalogue[10].entries()){
 const H=high(W);
 for(let S=H;S;S=(S-1)&H){
  const k=p(S);
  if((k!==4&&k!==5)||slots(W,S).some(u=>p(W[u]&S)>2)||shape(W,S)!==k+':'+k)continue;
  if(k===4)cycles4++;else cycles5++;
  cycleParents[k].add(j);
  const outside=slots(W,((1<<W.length)-1)^S).filter(i=>!(W[i]&S));
  offCounts[k].add(outside.length);
  if(k===5)assert.equal(outside.length,0);
  else {
   assert(outside.length<=2);
   for(const u of outside)for(const v of outside)assert.equal(W[u]>>v&1,0);
  }
 }
}
assert.deepEqual([...cycleParents[4]],[2,3,13]);
assert.deepEqual([...cycleParents[5]],[2,14]);
assert.equal(cycles4,27);assert.equal(cycles5,33);
assert.deepEqual([...offCounts[4]].sort(),[0,2]);

// Enumerate all ordered subsets of the marked degree-ten chart selected to be S,
// then delete the 0/1/2 marked f9 vertices, respecting AB's actual edge.
const clips=new Map();
for(const W of catalogue[10]){
 const H=high(W);
 for(let S=H;;S=(S-1)&H){
  if(!slots(W,S).some(u=>p(W[u]&S)>degNew)){
   for(let J=S;;J=(J-1)&S){
    const k=p(J);
    if(k<=2){
     const ab=k===2&&slots(W,J).some(u=>W[u]&J)?1:0;
     const key=k+':'+ab;
     if(!clips.has(key))clips.set(key,new Set());
     clips.get(key).add(shape(W,S^J));
    }
    if(!J)break;
   }
  }
  if(!S)break;
 }
}
const table=Object.fromEntries([...clips].sort().map(([k,x])=>[k,[...x].sort()]));
assert.deepEqual(table['0:0'],[...candidates.keys()].sort());
for(const k of ['1:0','2:0','2:1'])assert(!table[k].includes('5:5'));
assert(!table['2:1'].some(s=>s.includes('4:3')||s.includes('4:4')));
assert(!table['2:0'].some(s=>s.includes('4:3')));
assert.deepEqual(table['2:0'].filter(s=>s.includes('4:4')),['4:4']);

// For the actual common witnesses of AB, codegrees are 2/3/4.  Digits 1/2/3
// encode exactly those positive codegrees on the six exceptional pairs.
function abWitnesses(word){
 const t=+word[0]+1;
 if(t===1)return true;
 const known=[];
 for(const [u,v] of [[1,3],[2,4]])if(+word[u]&&+word[v])known.push([+word[u]+1,+word[v]+1]);
 if(known.length===2&&+word[5])return false; // K4
 function fill(pair){
  if(pair.length===t){
   return [0,1].every(i=>witnessSignatures[t].has(pair.map(x=>x[i]).sort().join('')));
  }
  for(const a of [2,3,4])for(const b of [2,3,4])if(a!==4||b!==4)
   if(fill([...pair,[a,b]]))return true;
  return false;
 }
 return fill(known);
}
function allowed(word,s){
 // With any ordinary P or doubly high degree-nine label, CD is a nonedge.
 const a=+(word[1]==='3'&&word[2]==='3');
 const b=+(word[3]==='3'&&word[4]==='3');
 const common=+(word[1]!=='0'&&word[2]!=='0')+(word[3]!=='0'&&word[4]!=='0');
 if(word[5]!=='0'&&(s!==''||a+b))return false;
 // An A/B edge, even if not low, is tracked when both are doubly high.
 const key=(a+b)+':'+(a&&b&&word[0]!=='0'?1:0);
 if(!clips.get(key).has(s))return false;
 if(s.includes('5:5')&&common)return false;
 if(s.includes('4:4')&&common===2&&word[0]!=='0')return false;
 return true;
}

const E=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
function decode(word){
 const D=range(4).map(()=>range(4).map(()=>0));
 E.forEach(([i,j],k)=>D[i][j]=D[j][i]=+word[k]?+word[k]+1:0);
 return D;
}
function profile(D,e,mode){
 const neighbours=range(4).filter(f=>D[e][f]>0), choices=new Map(), common=neighbours.filter(f=>f<2&&D[f][2]&&D[f][3]);
 for(const W of e<2?f9:catalogue[10]){
  const d=W.map(p), H=high(W), A=[];
  const record=used=>{
    const v=[0,0,0,0];
    neighbours.forEach((f,j)=>{
     v[f]=p(W[A[j]]&H&~used);
    });
    let allowedMask=0;
    if(e<2 && D[e][2]===4 && D[e][3]===4) allowedMask=(1<<A[neighbours.indexOf(2)])|(1<<A[neighbours.indexOf(3)]);
    const h=p(H&~used);
    const O=slots(W,((1<<W.length)-1)^used).filter(i=>d[i]===2).length;
    const U=neighbours.length===1?[1,2].map(n=>slots(W,((1<<W.length)-1)^used).filter(i=>d[i]===3&&(W[i]>>A[0]&1)&&p(W[i]&H&~used)>=n).length):[0,0];
    const keyK=e>=2&&D[0][1]&&[2,3].every(f=>[0,1].some(g=>D[g][f]&&!D[g][5-f]))?neighbours.findIndex(g=>g<2&&!D[g][5-e]):-1;
    const T=slots(W,((1<<W.length)-1)^used).filter(i=>d[i]===2&&(W[i]&used)===W[i]&&neighbours.every((f,j)=>!(W[i]>>A[j]&1)||f>=2||D[e][f]<4)).length;
    const forced=slots(W,((1<<W.length)-1)^used).filter(i=>d[i]===2 && p(W[i]&H)===2 && (W[i]&H)!==allowedMask).length;
    const key=[h,forced,T,O,...U,...v].join(',');
    const val=choices.get(key)??{h,forced,T,O,U,v,shapes:new Map()}; choices.set(key,val);
    if(e<2){val.shapes=null;return;}
    const HH=H&~used;
    const take=T=>{
     const good=slots(W,T).every(u=>{
      const linked=common.filter(f=>W[u]>>A[neighbours.indexOf(f)]&1);
      return p(W[u]&T)+linked.length<=2 && linked.every(f=>D[f][2]===D[f][3]&&D[f][2]>=3);
     });
     if(good){
      const k=shape(W,T), n=keyK<0?0:p(W[A[keyK]]&T);
      val.shapes.set(k,Math.max(val.shapes.get(k)??0,n));
     }
    };
    if(mode===0){for(let T=HH;;T=(T-1)&HH){take(T);if(!T)break;}}
    else{
     const S=slots(W,HH);
     function go(i,T){if(i===S.length){take(T);return;}go(i+1,T);go(i+1,T|(1<<S[i]));}
     go(0,0);
    }
   };
  const rec=(k,used)=>{
   if(k===neighbours.length){record(used);return;}
   const f=neighbours[k];
   for(const i of range(W.length))if(!(used>>i&1)&&d[i]===D[e][f]&&A.every((q,j)=>Boolean(W[i]>>q&1)===Boolean(D[f][neighbours[j]]))){
    A.push(i);rec(k+1,used|(1<<i));A.pop();
   }
  };
  if(mode===0)rec(0,0);
  else{
   function iterate(k){
    if(k===neighbours.length){
     const used=A.reduce((m,i)=>m|(1<<i),0);
     if(p(used)!==A.length)return;
     for(let a=0;a<A.length;a++)for(let b=a+1;b<A.length;b++)
      if(Boolean(W[A[a]]>>A[b]&1)!==Boolean(D[neighbours[a]][neighbours[b]]))return;
     record(used);return;
    }
    for(const i of range(W.length))if(d[i]===D[e][neighbours[k]]){A.push(i);iterate(k+1);A.pop();}
   }
   iterate(0);
  }
 }
 return [...choices.values()];
}
function canFit(D,B,shapeKey,mode){
 const [ps,ds]=candidates.get(shapeKey);
 const x=E.filter(([i,j])=>D[i][j]===4).length, k=E.filter(([i,j])=>D[i][j]===2).length;
 let spare=x+ds-k;
 if(spare<0)return false;
 const cap=(i,j)=>D[i][j]-range(4).filter(k=>D[i][k]&&D[j][k]).length;
 let use=[];
 const allowable=E.filter(([i,j])=>i<2&&!D[i][j]);
 function packPass(h,cost,T,N,K,U){
  const initial=h.reduce((a,b)=>a+b,0);
  if(initial&1)return false;
  const Eedges=E.filter(([i,j])=>D[i][j]);
  const matching=Eedges.length===2&&new Set(Eedges.flat()).size===4;
  const credit=2*K+(matching?2*(U[0]+U[1]):0);
  function terminal(){
   const q=h.reduce((a,b)=>a+b,0), P=ps+(initial-q)/2;
   if(Math.max(q/2,...h)+cost>spare)return false;
   return N<=2*spare+q-cost && 2*(P-ds)+N<=2*spare+q+T+credit;
  }
  if(mode===1){
   const memo=new Set();
   function takeAny(){
    const key=h.join(',');
    if(memo.has(key))return false;
    memo.add(key);
    if(terminal())return true;
    for(let i=0;i<2;i++)if(h[i])for(let j=i+1;j<4;j++)if(h[j]&&D[i][j]===0){
     h[i]--;h[j]--;const pass=takeAny();h[i]++;h[j]++;if(pass)return true;
    }
    return false;
   }
   return takeAny();
  }
  function match(r){
   if(r===allowable.length)return terminal();
   const [i,j]=allowable[r], m=Math.min(h[i],h[j]);
   for(let t=m;t>=0;t--){h[i]-=t;h[j]-=t;const pass=match(r+1);h[i]+=t;h[j]+=t;if(pass)return true;}
   return false;
  }
  return match(0);
 }
 function rec(i,cost){
  if(cost>spare)return false;
  if(i===4){
   if(mode===1&&E.some(([i,j])=>D[i][j]&&use[i].v[j]+use[j].v[i]>cap(i,j)))return false;
   const h=use.map(u=>u.h);
   if(h[2]<ps||h[3]<ps)return false;
   h[2]-=ps;h[3]-=ps;
   const T=use.reduce((n,a)=>n+a.T,0), N=use.reduce((n,a)=>n+a.O-a.T,0);
   const K=Math.min(use[2].shapes.get(shapeKey),use[3].shapes.get(shapeKey));
   const U=[0,1].map(i=>Math.min(...use.map(a=>a.U[i])));
   return packPass(h,cost,T,N,K,U);
  }
  for(const a of B[i])if((!a.shapes||a.shapes.has(shapeKey))&&(mode===1||use.every((b,j)=>!D[i][j]||a.v[j]+b.v[i]<=cap(i,j)))){
    use.push(a);const ok=rec(i+1,cost+a.forced);use.pop();if(ok)return true;
  }
  return false;
 }
 return rec(0,0);
}


function ordinaryControls(){
 let count=0,matchSignals=0,highCount=0;
 for(const W of ordinary){
  const lows= W.reduce((m,x,i)=>m|(p(x)===2?1<<i:0),0), H=high(W);
  if(!H){
   const good=[];
   for(let S=lows;;S=(S-1)&lows){
    const who=slots(W,S), t=who.length;
    if(t*2>p(lows)&&who.every(u=>!(W[u]&S))){
     const M=who.reduce((m,u)=>m|W[u],0), tag=slots(W,M);
     assert.equal(tag.length,4);
     assert(tag.every(u=>p(W[u])===3&&p(W[u]&M)===1&&p(W[u]&S)>=1));
     if(t===4)assert(tag.every(u=>p(W[u]&S)===2));
     good.push(S);count++;
    }
    if(!S)break;
   }
   const other=slots(W,lows).reduce((L,i)=>L.concat(L.map(m=>m|(1<<i))),[0]).filter(S=>p(S)*2>p(lows)&&slots(W,S).every(u=>!(W[u]&S)));
   assert.deepEqual(good.sort((a,b)=>a-b),other.sort((a,b)=>a-b));
   if(good.length)matchSignals++;
  }else{
   assert.equal(p(H),2);
   const [a,b]=slots(W,H);
   assert(!(W[a]>>b&1));
   const common=W[a]&W[b], nonbridge=lows^common;
   assert.equal(p(common),2);assert.equal(lows&common,common);
   const sig=slots(W,nonbridge).map(u=>W[u]);
   assert.equal(new Set(sig).size,sig.length);
   assert(sig.every(x=>p(x&H)===1));
   assert.equal(sig.filter(x=>x>>a&1).length,sig.filter(x=>x>>b&1).length);
   assert(slots(W,255^H).every(u=>W[u]&H));
   if(sig.length===2){
    const [u,v]=sig.map(x=>slots(W,x&~H)[0]);
    assert.notEqual(u,v);assert(W[u]>>v&1);
   }
   highCount++;
  }
 }
 assert.deepEqual([highCount,count,matchSignals],[3,6,2]);
 console.log('ordinary atlas control high/positive-excess-subsets/no-high-rows',highCount,count,matchSignals);
}
ordinaryControls();
const input=require('node:fs').readFileSync(process.argv.at(-1),'utf8').trim().split(/[\s,]+/);
assert(input.every(w=>/^[0-3]{6}$/.test(w)));assert.equal(new Set(input).size,input.length);
const shapeTable=[...candidates.keys()].sort();
const witnessReject=[],eliminated=[],reclassified=[],unchanged=[];
const rowList=[];
const freeze=a=>JSON.stringify(a.map(x=>[x.h,x.forced,x.T,x.O,x.U,x.v,x.shapes&&[...x.shapes].sort()]).map(x=>JSON.stringify(x)).sort());
for(const w of input){
 if(!abWitnesses(w)){witnessReject.push(w);rowList.push({w,prior:[],allowed:[],status:'shared-witness rejection'});continue;}
 const D=decode(w);
 const B=range(4).map(i=>profile(D,i,0)),C=range(4).map(i=>profile(D,i,1));
 for(const i of range(4))assert.equal(freeze(B[i]),freeze(C[i]),'different exact projection record sets for '+w+' at '+i);
 const prior=shapeTable.filter(s=>allowed(w,s));
 const clip=prior.filter(s=>canFit(D,B,s,0));
 const clip2=prior.filter(s=>canFit(D,C,s,1));
 assert.deepEqual(clip,clip2,'independent pair allocations disagree at '+w);
 const status=!clip.length?'ledger rejection':clip.length<prior.length?'shape restricted':'unchanged';
 if(!clip.length)eliminated.push(w); else if(clip.length<prior.length)reclassified.push(w); else unchanged.push(w);
 rowList.push({w,prior,allowed:clip,status});
}
console.log(JSON.stringify({witnessReject,eliminated,reclassified,unchanged}));
console.log('witness / ledger / shape-restricted / unchanged:',witnessReject.length,eliminated.length,reclassified.length,unchanged.length);
for(const row of rowList)console.log(JSON.stringify(row));

if(input.length===28){
 assert.deepEqual(witnessReject,[]);assert.deepEqual(eliminated,[]);
 assert.deepEqual(rowList.find(r=>r.w==='200020').allowed,['1:0,3:2','3:2','4:3','4:4','5:5']);
 assert.deepEqual(rowList.find(r=>r.w==='002200').allowed,['1:0,2:1','1:0,3:2','2:1','2:1,2:1','3:2','4:3','4:4']);
 const matching=[], eligibleBoth=[];
 for(const w of input){
  const D=decode(w), edges=E.filter(([u,v])=>D[u][v]);
  if(edges.length===2&&new Set(edges.flat()).size===4)matching.push(w);
  if(D[0][1]&&[2,3].every(f=>[0,1].some(e=>D[e][f]&&!D[e][5-f])))eligibleBoth.push(w);
 }
 assert.deepEqual(matching,['002200','002300','003300']);
 assert.deepEqual(eligibleBoth,['202300','203300','302300','303300']);
 console.log(JSON.stringify({matching,eligibleBoth}));
}
console.log('PASS exact two-allocation projected sparse-arrow ledger for '+input.length+' words');
