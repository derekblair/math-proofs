'use strict';
function audit(raw){
 const data=JSON.parse(raw.replace(/\d+/g,s=>'"'+s+'"'));
 const out={quadratic:0,advance:0,greatest:0,mixed:0,squares:0};
 const must=(c,m)=>{if(!c)throw Error(m)};
 function* shuffle(a,b){if(!a||!b){yield a+b;return}for(const t of shuffle(a.slice(1),b))yield a[0]+t;for(const t of shuffle(a,b.slice(1)))yield b[0]+t}
 function visit(pre,order,front,cert){
  const keys=Object.keys(pre),prefix=order.slice(0,-front.length),v=front[0],rest=front.slice(1);
  if(cert==='G'){must(front.length===3&&pre[v].length===prefix.length&&[...prefix].every(c=>pre[v].includes(c)),'greatest');for(const j of rest)must([...prefix].some(i=>[...pre[j]].every(c=>pre[i].includes(c))),'predecessor inclusion');out.greatest++;return}
  if(!Array.isArray(cert)){
   must(Array.isArray(cert.advance)&&Object.keys(cert).length===1&&[2,3].includes(front.length),'advance');out.advance++;
   const pool=[...'wtzjklmnpqrs'].filter(x=>!(x in pre)),avail=[];
   for(let i=0;i<2**prefix.length;i++){
    const d=[...prefix].filter((_,j)=>i>>>(prefix.length-1-j)&1).join('')+v;
    if([...d].every(j=>[...pre[j]].every(x=>d.includes(x))))avail.push(d)
   }
   let k=0;
   function build(q,newlist,n){if(newlist.length===n){for(const f of shuffle(rest,newlist)){must(k<cert.advance.length,'missing child');visit(q,prefix+v+f,f,cert.advance[k++])}return}const j=pool[newlist.length];must(j,'label');for(const d of avail)build({...q,[j]:d},newlist+j,n)}
   for(let n=0;n<=3-rest.length;n++)build(pre,'',n);
   must(k===cert.advance.length,'extra children');return;
  }
  const B=Object.fromEntries(keys.map((k,i)=>[k,1<<i])),mask=s=>[...s].reduce((a,x)=>a|B[x],0),ALL=(1<<keys.length)-1;
  const pred=keys.map(k=>mask(pre[k])),table=new Map();
  function walk(I){if(table.has(I))return;const ns=[];for(let j=0;j<keys.length;j++)if(!(I&(1<<j))&&!(pred[j]&~I))ns.push(j);table.set(I,ns);for(const j of ns)walk(I|1<<j)}
  walk(0);const en=[...table],active=en.map(([I])=>I).filter(I=>(I&mask(front))&&!en.some(([J,ns])=>(I&J)===I&&ns.length===3)),on=new Set(active);must(on.has(ALL),'no full');
  const e=Array(ALL+1).fill(0);e[0]=1;for(let I=0;I<=ALL;I++)if(table.has(I))for(const j of table.get(I))e[I|1<<j]+=e[I];
  const pairs=[];for(let i=0;i<order.length;i++)for(let j=i+1;j<order.length;j++){const a=keys.indexOf(order[i]),b=keys.indexOf(order[j]);if(!(pred[b]&(1<<a)))pairs.push([a,b])}
  const unsure=pairs.map(([i,j])=>active.filter(I=>!(I&(1<<i|1<<j))&&!(pred[j]&~(I|pred[i]))));
  const W=cert.map(([i,w])=>[Number(i),BigInt(w)]);must(W.every(([i,w])=>Number.isSafeInteger(i)&&i>=0&&w>=0n),'bad weights');
  function scalar(x){
   const E=[],F=Array(ALL+1).fill(0);active.forEach((I,k)=>E[I]=x[k]);
   for(let I=ALL;I>=0;I--)if(table.has(I)){let f=E[I]??0;for(const j of table.get(I))f+=F[I|1<<j];F[I]=f}
   const R=[],rows=[];
   pairs.forEach(([i,j],a)=>{
    let A=0;for(const [I,ns] of en)if(!(I&1<<i)&&ns.includes(j))A+=e[I]*F[I|1<<j];
    const r=F[0]-3*A;R.push(r);const J=unsure[a];
    function add(K){const H=K.reduce((a,b)=>a&b,ALL)|pred[i],z=K.reduce((a,I)=>a+e[I]*E[I],0);rows.push(r*F[H]-3*z*F[H|1<<j])}
    if(J.length){add(J);if(J.length>1)for(const I of J)add([I])}
   });
   for(const [I,ns] of en){
    for(let i=0;i<ns.length;i++)for(let j=i+1;j<ns.length;j++){const a=1<<ns[i],b=1<<ns[j];rows.push(F[I]*F[I|a|b]-F[I|a]*F[I|b])}
    if(on.has(I))for(const j of ns){const K=I|1<<j;must(on.has(K),'support');rows.push(E[K]*F[I]-E[I]*F[K])}
   }
   const vec=[...R,...x];for(let i=0;i<R.length;i++)for(let j=i;j<vec.length;j++)rows.push(R[i]*vec[j]);
   let t=0n;for(const [i,w] of W){must(Number.isSafeInteger(rows[i]),'row range');t+=BigInt(rows[i])*w}return t;
  }
  const x=active.map(()=>0),sq=[];
  for(let i=0;i<x.length;i++){x[i]=1;const c=scalar(x);x[i]=0;must(c<=0n&&(active[i]!==ALL||c<0n),'square');sq.push(c);out.squares++}
  for(let i=0;i<x.length;i++)for(let j=i+1;j<x.length;j++){x[i]=x[j]=1;const c=scalar(x);x[i]=x[j]=0;must(c-sq[i]-sq[j]<=0n,'mixed');out.mixed++}
  out.quadratic++;
 }
 must(Array.isArray(data)&&data.length===1,'root');visit({b:'',a:'',x:'b',y:'b'},'baxy','axy',data[0]);return out
}

if(require.main===module){
 const fs=require('node:fs'),crypto=require('node:crypto');
 const raw=fs.readFileSync(process.argv[2]);
 const got=crypto.createHash('sha1').update('blob '+raw.length+'\x00').update(raw).digest('hex');
 if(got!=='a993e3931c87ea127bada579277efdee5f49b1ce')throw Error('unexpected Git blob');
 console.log(JSON.stringify(audit(raw.toString('utf8'))));
}
