'use strict';
const report=(()=>{
const pop=x=>{let p=0;for(;x;x&=x-1)p++;return p;};const wide=x=>{const V=[];for(;x;x&=x-1)V.push(31-Math.clz32(x&-x));return V;};const assert={equal:(a,b)=>{if(a!==b)throw [a,b];},notEqual:(a,b)=>{if(a===b)throw a;}}; let r9=0;
function autos(W){
 const X=[];function rec(P,u){
  let i=P.length;if(i===W.length){X.push(P.slice());return;}
  for(let j=0;j<W.length;j++)if(!(u>>j&1)&&P.every((k,h)=>(W[i]>>h&1)===(W[j]>>k&1))){
   P.push(j);rec(P,u|1<<j);P.pop();
  }
 }rec([],0);return X;
}
const pairList=[];
for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)pairList.push([i,j]);
const ix=(a,b)=>pairList.findIndex(([x,y])=>x===Math.min(a,b)&&y===Math.max(a,b));
const perms=autos(Array(6).fill(0)),permMask=perms.map(p=>pairList.map(([a,b])=>ix(p[a],p[b])));
assert.equal(perms.length,720);
function edge(A,i,j){assert.notEqual(i,j);A[i]|=1<<j;A[j]|=1<<i;}
function orbitMask(w){
 let best=w;const stab=[];
 for(let u=0;u<perms.length;u++){
  const p=permMask[u],m=p.reduce((b,j,i)=>b|((w>>j&1)<<i),0);
  if(m<best)best=m;
  if(m===w)stab.push(u);
 }
 return [best,stab];
}
function maskTable(){
 const masks=[];
 for(let w=0;w<1<<15;w++){
  const A=Array(6).fill(0),x=pop(w);
  if(x<Math.max(1,r9)||x>9)continue;
  pairList.forEach(([a,b],i)=>{if(w>>i&1)edge(A,a,b);});
  if(A.some(a=>pop(a)>3||wide(a).some(j=>A[j]&a)))continue;
  const [best,aut]=orbitMask(w);
  if(w===best)masks.push({A,w,aut});
 }
 return masks;
}
function multisetCycles(left,min,p,emit){
 emit(p);
 for(let d=min;d<=left;d++)multisetCycles(left-d,d,p.concat(d),emit);
}
function scan({A:initial,w,aut},emit){
 const x=pop(w),qtotal=18-r9-2*x, umax=9-3*r9/2;
 if(qtotal<0)return 0;
 const non=pairList.flatMap((_,i)=>!(w>>i&1)?[i]:[]),n=Array(15).fill(0),hd=initial.map(pop);
 const known=new Set();let num=0;
 function tryP(t,P){
  if(P>qtotal/2||P>umax)return;
  if(t<non.length){
   const k=non[t],[a,b]=pairList[k],cap=Math.min(3-hd[a],3-hd[b],qtotal/2-P,umax-P);
   for(let z=0;z<=cap;z++){n[k]=z;hd[a]+=z;hd[b]+=z;tryP(t+1,P+z);hd[a]-=z;hd[b]-=z;}
   return;
  }
  const q=qtotal-2*P;
  if(P+q>umax||hd.reduce((s,k)=>s+Math.max(0,2-k),0)>q)return;
  function paths(Rleft,p){
   if(p.length<q/2){for(let z=p.at(-1)||0;z<=Rleft;z++)paths(Rleft-z,p.concat(z));return;}
   function fill(m){
    if(hd.reduce((s,k)=>s+Math.max(0,2-k),0)>q-m.length)return;
    if(m.length===q){
     if(hd.some(h=>h<2)||hd.filter(h=>h===2).length!==r9)return;
     multisetCycles(Rleft,4,[],cyc=>{
      // E automorphisms act on P-pair counts and Q-path endpoint names.
      let best=null;
      for(const k of aut){
       const p1=perms[k],pn=Array(15);permMask[k].forEach((j,i)=>{pn[j]=n[i];});
       const paths=p.map((z,j)=>{
        const a=p1[m[2*j]],b=p1[m[2*j+1]];
        return [z,Math.min(a,b),Math.max(a,b)].join(',');
       }).sort().join(';');
       const sig=pn.join('')+'|'+paths+'|'+cyc.join(',');
       if(best===null||sig<best)best=sig;
      }
      if(known.has(best))return;known.add(best);num++;
      emit({initial,n:n.slice(),p,m:m.slice(),cyc});
     });
     return;
    }
    const j=m.length>>1;
    for(let h=0;h<6;h++){
     if(hd[h]===3||m.length%2&&h<m.at(-1)||m.length%2&&!p[j]&&h===m.at(-1))continue;
     if(m.length%2&&j&&p[j]===p[j-1]&&6*m.at(-1)+h<6*m.at(-3)+m.at(-2))continue;
     hd[h]++;fill(m.concat(h));hd[h]--;
    }
   }
   fill([]);
  }
  paths(umax-P-q,[]);
 }
 tryP(0,0);return num;
}

function independentKeys(E,r){
 const d=E.A.map(pop),allowed=pairList.map(([i,j])=>!(E.A[i]>>j&1)), n=Array(15).fill(0),U=9-3*r/2;
 const keys=new Set();
 const trans=E.aut.map(i=>perms[i]);
 const designations=[];for(let m=0;m<64;m++)if(pop(m)===r)designations.push(d.map((_,i)=>3-(m>>i&1)));
 function canKey(n,P,cycs){
  let lo;
  for(const p of trans){
   const Nd=Array(15);pairList.forEach(([i,j],k)=>{Nd[ix(p[i],p[j])]=n[k];});
   const Q=P.map(([len,i,j])=>[len,Math.min(p[i],p[j]),Math.max(p[i],p[j])].join(',')).sort().join(';');
   const s=Nd.join('')+'|'+Q+'|'+cycs.join(',');
   if(lo===undefined||s<lo)lo=s;
  }
  return lo;
 }
 function countP(k,used){
  if(k<15){
   if(!allowed[k]){countP(k+1,used);return;}
   const [a,b]=pairList[k], cap=Math.min(3-d[a],3-d[b],U-used);
   for(let x=0;x<=cap;x++){d[a]+=x;d[b]+=x;n[k]=x;countP(k+1,used+x);d[a]-=x;d[b]-=x;}
   return;
  }
  for(const H of designations){
   const D=H.map((h,i)=>h-d[i]);
   if(D.some(x=>x<0))continue;
   const q=D.reduce((s,x)=>s+x,0);
   if(q%2||used+q>U)continue;
   const pairings=new Set();
   function choosePair(M){
    const a=D.findIndex(x=>x>0);
    if(a<0){
     const K=M.map(p=>p.join(',')).sort().join(';');
     if(pairings.has(K))return;
     pairings.add(K);
     M=M.slice().sort(([a,b],[c,d])=>a-c||b-d);
     function alloc(k,L,Q){
      if(k===M.length){
       for(let i=0;i<=L;i++){
        if(i>0&&i<4)continue;
        if(i)keys.add(canKey(n,Q,[i]));else keys.add(canKey(n,Q,[]));
        if(i>=8)for(let u=4;2*u<=i;u++)keys.add(canKey(n,Q,[u,i-u]));
       }
       return;
      }
      const [a,b]=M[k],same=k>0&&M[k-1][0]===a&&M[k-1][1]===b;
      let m=a===b?1:0;if(same)m=Math.max(m,Q[k-1][0]);
      for(let x=m;x<=L;x++)alloc(k+1,L-x,Q.concat([[x,a,b]]));
     }
     alloc(0,U-used-q,[]);
     return;
    }
    D[a]--;
    for(let b=a;b<6;b++)if(D[b]){D[b]--;choosePair(M.concat([[a,b]]));D[b]++;}
    D[a]++;
   }
   choosePair([]);
  }
 }
 countP(0,0);
 const current=new Set();
 const total=scan(E,v=>{const P=v.p.map((l,j)=>[l,v.m[2*j],v.m[2*j+1]]);current.add(canKey(v.n,P,v.cyc));});
 const left=[...keys].filter(k=>!current.has(k)),right=[...current].filter(k=>!keys.has(k));
 if(left.length||right.length||total!==keys.size)throw {r,w:E.w,total,expected:keys.size,left:left.slice(0,3),right:right.slice(0,3)};
 return keys.size;
}
const report=[];
for(const r of [4,2,0]){
 r9=r;const ms=maskTable(),S=ms.map(E=>[E.w,independentKeys(E,r)]);
 report.push({r,rows:S.length,keys:S.reduce((s,x)=>s+x[1],0),S});
}
return report;

})();
for(const {r,rows,keys} of report)console.log('r='+r,'masks='+rows,'exact skeleton keys='+keys);
