
function twice(O1,O2,E,e=-1){
 const m=E.length,n=2*m, ring=C=>C.map((v,i)=>[v,C[(i+1)%C.length]]);
 const O1e=ring(O1), O2e=ring(O2), Ee=ring(E), stats={min:Infinity,max:0,total:0,good:0,both:0,protected:0,nullityLow:0,witness:null};
 function fill(O,degs){
   const k=O.length;
   let options=[];
   for(const first of [0,1]){
    let b=Array(k),p=first,valid=true;
    for(let i=0;i<k;i++){b[i]=degs[O[i]]-p;p=b[i];if(p!==0&&p!==1){valid=false;break;}}
    if(valid&&p===first)options.push(ring(O).filter((_,i)=>!b[i]));
   }
   if(options.length!==1)throw Error("not unique odd completion");
   return options[0];
 }
 function count(edges){
   const adj=Array.from({length:n},()=>[]);for(const [u,v] of edges){adj[u].push(v);adj[v].push(u)}
   if(adj.some(x=>x.length!==2))throw Error("not 2 regular");
   const seen=new Set();let k=0;
   for(let x=0;x<n;x++)if(!seen.has(x)){k++;let Q=[x];seen.add(x);for(let v of Q)for(let w of adj[v])if(!seen.has(w)){seen.add(w);Q.push(w)}}
   return k;
 }
 for(const aa of O1)for(const bb of O2)for(const flip of [false,true]){
    let a=(flip?bb:aa)>>1,b=(flip?aa:bb)>>1;
    const inI=i=>a<b?(a<=i&&i<b):(i>=a||i<b);
    let R=Array.from({length:m},(_,i)=>[2*i+1,(2*i+(inI(i)?2:0))%n]),D=Array(n).fill(0);
    for(const [u,v] of R){D[u]++;D[v]++}
    let RS=R.concat(fill(O1,D),fill(O2,D)),cc=[0,1].map(p=>count(RS.concat(Ee.filter((_,i)=>i%2===p))));
    stats.total++;stats.min=Math.min(stats.min,...cc);stats.max=Math.max(stats.max,...cc);
    if(cc[0]+cc[1]<=3)stats.nullityLow++;
    if(cc[0]===1||cc[1]===1){stats.good++;if(cc[0]===1&&cc[1]===1)stats.both++;if(e<0||R.some(([x,y])=>(x===e&&y===(e+1)%n)||(y===e&&x===(e+1)%n)))stats.protected++;
      if(!stats.witness)stats.witness={a,b,cc,R};}
 }
 return stats;
}

function trapExample(w){
 const m=80*w+10;
 const O1=[0,2,4];
 const cells=[];
 for(let t=0;t<w;t++)for(let k=0;k<8;k++){
   const x=k>>2,p=(k>>1)&1,q=k&1,i=10+48*t+5*k,j=i+2;
   cells.push({op:[i+x,j+x],ep:[i,j],p,q});
 }
 const base=Array.from({length:m},(_,i)=>i);
 function place(pair,parity,excluded){
  const all=cells.flatMap(pair), pool=base.filter(x=>!all.includes(x)&&!excluded.includes(x));
  const L=[];
  for(const c of cells){
   if(L.length%2!==parity(c))L.push(pool.shift());
   L.push(...pair(c));
  }
  return L.concat(pool);
 }
 const O2=place(c=>c.op,c=>c.p,[0,1,2]).map(x=>2*x);
 const E=place(c=>c.ep,c=>c.q,[]).map(x=>2*x+1);
 return [O1,O2,E];
}

const small=twice([0,4,8,12,16],[2,6,10,14,18],[1,3,5,7,9,11,13,15,17,19],19);
const generated=trapExample(3),large=twice(...generated);
if(small.total!==50||small.good||large.total!==1482||large.good)throw Error("failure");
console.log(JSON.stringify({small,n:generated.flat().length,large}));
