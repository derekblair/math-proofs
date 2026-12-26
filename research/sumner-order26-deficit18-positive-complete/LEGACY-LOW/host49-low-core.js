const fs=require('fs');
const groups=new Map();
for(let row of fs.readFileSync(0,'utf8').trim().split('\n')){
 let [b,e,Q,m,k,l,K,R,out,T,...P]=row.split(' ').map(Number);
 const id=[b,l,P.join(',')].join(':');
 if(!groups.has(id))groups.set(id,[]);
 groups.get(id).push([m,k,K,R,out,Q,e,l,b,T]);
}
const nreal=17, rooted=[[],[[]]];
for(let n=2;n<=17;n++){
 const pool=rooted.flatMap((z,b)=>z.map(t=>[b,t]));const P=[];
 function f(r,j,z){if(!r){P.push(z);return;}
  for(let i=j;i<pool.length;i++){const [b,w]=pool[i];if(b>r)break;f(r-b,i,z.concat([w]));}
 }
 f(n-1,0,[]);rooted[n]=P;
}
function skels(n){
 const R=new Map();
 for(const t of rooted[n]){
  const A=[];function walk(t,p){const v=A.length;A.push([]);if(p>=0){A[p].push(v);A[v].push(p);}for(const s of t)walk(s,v);}
  walk(t,-1);
  function key(u,p){return "("+A[u].filter(w=>w!==p).map(w=>key(w,u)).sort().join("")+")";}
  const code=A.map((_,u)=>key(u,-1)).sort()[0];
  R.set(code,A);
 }
 return [...R.values()];
}

const caps=[0,1,2,4,6,8,10,12,14,16,18,21,22,24,26,28,31,41];
function U(n,l){
 if(n<=2)return n;
 let c=Math.min(caps[n],Math.floor(1.5*(n+l))-3);
 if(l===2)c=Math.min(c,n+(n===3||n===5||n===7));
 if(l===3&&n>=5)c=Math.min(c,n+1);
 if(n===13&&l<=4)c=Math.min(c,22);
 if(n===12&&l<=5)c=Math.min(c,20);
 if(n===11&&l<=6)c=Math.min(c,19);
 return c;
}
const MAX=5;const needed=new Set([...groups.keys()].map(x=>x.split(':').slice(0,2).join(':')+':')); 
for(let b=10;b<=17;b++){
 if(![...groups.keys()].some(k=>k.startsWith(b+':')))continue;
 let checked=0,miss=0;
 const bad=new Map();
 const shapes=skels(b);if(shapes.length!==({10:106,11:235,12:551,13:1301,14:3159,15:7741,16:19320,17:48629})[b]) throw Error('unsigned underlying roster');
 for(const A of shapes){
  const l=A.filter(L=>L.length===1).length;
  const type=[b,l].join(':')+':';
  if(!needed.has(type))continue;
  const P=A.map((L,u)=>[L.filter(v=>A[v].length===1).length,L.filter(v=>A[v].length>1).length]);
  let rootSeen=new Set();
  function key(v,p){return "("+A[v].filter(w=>w!==p).map(w=>key(w,v)).sort().join("")+")";}
  for(let r=0;r<b;r++){
   const rkey=key(r,-1);if(rootSeen.has(rkey))continue;rootSeen.add(rkey);
   const t=type+P.map(([g,c],v)=>g?100*g+10*c+Number(A[r].length===1&&A[r][0]===v):0).filter(v=>v).sort((u,v)=>u-v).join(',');
   if(!groups.has(t))continue;
   checked++;
   let rows=groups.get(t).slice();
   const parent=[],child=[],Psize=[],Pleaf=[];
   function sizes(v,p){
    parent[v]=p;Psize[v]=1;Pleaf[v]=0;child[v]=[];
    for(const w of A[v])if(w!==p){
     child[v].push(w);sizes(w,v);Psize[v]+=Psize[w];Pleaf[v]+=Pleaf[w]+Number(A[w].length===1);
    }
   }
   sizes(r,-1);
   const mask=A.map((L)=>L.reduce((a,v)=>a|1<<v,0));
   const cap=A.map((L,v)=>U(Psize[v],Pleaf[v]+Number(child[v].length<=1)));
   const coreSeen=new Set();
   function trycore(C,n){
    if(!rows.length||coreSeen.has(C))return;
    coreSeen.add(C);
    if(n<b){
     let L=0,ms=0;const loads=[],whole=[];
     for(let v=0;v<b;v++)if(C>>v&1){
      let W=mask[v]&C;
      L+=Number(W&&(W&(W-1))===0);
      const jobs=[];
      for(const w of child[v])if(!(C>>w&1))jobs.push([Psize[w],cap[w]-Psize[w]]);
      let used=0,need=0;
      for(const [z,s] of jobs.sort((a,b)=>b[1]-a[1])){
       used+=z;need=Math.max(need,used+s);ms=Math.max(ms,s);whole.push([z,s]);
      }
      if(need)loads.push(need);
     }
     const u=U(n,L); loads.sort((a,b)=>b-a);
     let used=0,mg=0;for(const [z,s] of whole.sort((a,b)=>b[1]-a[1])){used+=z;mg=Math.max(mg,used+s-(b-n));}
     rows=rows.filter(([m,k,K,R,out,Q,e,l,b,T])=>{
      const E=m-u;if(E<0||b-n>T)return true;
      if(out>=mg&&m-k>mg&&E>=K+Math.floor(R/(m-k-mg)))return false;
      if(out<ms||m-k<=ms)return true;
      const X=K+(ms===0?0:Math.floor(R/(m-k-ms)));
      if(E>=X)return false;
      let sum=0;
      for(let i=0;i<loads.length&&i<X-E;i++){
       sum+=loads[i];if(sum>E-Math.floor((X-1-i)/2))return true;
      }
      return false;
     });
    }
    for(let v=0;v<b;v++)if(v!==r&&(C>>v&1)&&Psize[v]<=MAX&&(C&mask[v])===(1<<parent[v]))trycore(C^(1<<v),n-1);
   }
   trycore((1<<b)-1,b);
   if(rows.length){
    miss++;
    for(const z of rows){const kk=z.join(',');bad.set(kk,(bad.get(kk)||0)+1);}
   }
  }
 }
 if(miss||bad.size||checked!==({15:1740,16:16991,17:118780})[b])throw Error(JSON.stringify({b,MAX,checked,miss,missingRows:bad.size,profiles:[...bad]}));
 console.log(JSON.stringify({b,MAX,checked,miss,missingRows:bad.size}));
}
