"use strict";

function replay() {
  function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a<0n?-a:a;}
  function rat(a,b=1n){const g=gcd(a,b);return [a/g,b/g];}
  function plus(a,b){return rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);}
  function compare(a,b){const z=a[0]*b[1]-b[0]*a[1];return z>0n?1:z<0n?-1:0;}
  function mul(a,b){return rat(a[0]*b[0],a[1]*b[1]);}
  function prodLess(left,right){
    function product(parts){let N=1n,D=1n;for(const [v,w,e] of parts){N*=BigInt(v)**BigInt(e);D*=BigInt(w)**BigInt(e);}return [N,D];}
    return compare(product(left),product(right))<0;
  }
  function bits(x){let r=0;while(x){r++;x&=x-1;}return r;}
  function potential(P){
   const n=P.length,F=1<<n,w=Array(F).fill(null);w[0]=[1n,1n];
   for(let S=1;S<F;S++){
     let a=[0n,1n],b=[0n,1n];
     for(let I=S;;I=(I-1)&S){
       const ideal=P.every((pred,i)=>!(I&(1<<i)) || !(pred&S&~I));
       if(ideal){
         if(I!==S)a=plus(a,w[I]);
         if(I)b=plus(b,w[S^I]);
       }
       if(!I)break;
     }
     w[S]=mul(compare(a,b)>=0?a:b,[1n,BigInt((1<<bits(S))-1)]);
   }
   return w.at(-1);
  }
  let best=[0n,1n];
  for(let i=0;i<2;i++)for(let j=2;j<4;j++)for(let flip=0;flip<2;flip++){
   const p=[0,1,0,4];
   if(flip)p[i]|=1<<j;else p[j]|=1<<i;
   const w=potential(p);if(compare(w,best)>0) best=w;
  }
  if(compare(best,[124n,315n]))throw Error("four-element group factor");
  if(compare(potential([0,1]),[2n,3n]))throw Error("two-element factor");
  const W=[620,18970,211,199], [u,a,b,c]=W;
  const strict=[
   [[8,3,u],[24,25,a],[3,2,b+c]],
   [[31,35,u],[35,36,a],[64,9,b],[8,3,c]],
   [[29,30,a],[825,841,a],[49,48,a],[16,3,b],[8,3,c]],
   [[48,49,a],[8,3,2*c]]
  ];
  for(const terms of strict) if(!prodLess(terms,[[1,1,1]]))throw Error("strict bound");
  if(!prodLess([[2,1,u+b+c],[5,2,a]],[[30893,12500,u+a+b+c]]))throw Error("final base");

  function closure(rows){
   const p=rows.slice();
   for(let k=0;k<p.length;k++)for(let j=k+1;j<p.length;j++)if(p[j]&(1<<k))p[j]|=p[k];
   return p;
  }
  function matching(V, adjacent) {
   const used=new Set, groups=[];
   for(const i of V) if(!used.has(i)){
     const j=V.find(v=>v!==i && !used.has(v) && adjacent(i,v));
     if(j===undefined)continue;
     used.add(i);used.add(j);groups.push([i,j]);
   }
   return {groups,free:V.filter(x=>!used.has(x))};
  }
  function check(P) {
   const n=P.length,V=Array.from({length:n},(_,i)=>i);
   const cmp=(i,j)=>Boolean((P[i]&(1<<j)) || (P[j]&(1<<i)));
   const M=matching(V,cmp), units=[...M.groups,...M.free.map(i=>[i])];
   const ids=units.map((_,i)=>i);
   const aux=(i,j)=>units[i].some(u=>units[j].some(v=>cmp(u,v)));
   const first=matching(ids,aux), families=[...first.groups,...first.free.map(i=>[i])];
   const gf=families.map((_,i)=>i);
   const within=(i,j)=>families[i].some(u=>families[j].some(v=>aux(u,v)));
   const second=matching(gf,within);
   const x=first.groups.filter(pair=>pair.every(i=>units[i].length===2)).length;
   const y=first.groups.length-x, s=second.groups.length, m=M.groups.length;
   const kill1=new Set(first.groups.flat()), killedGroups=new Set(second.groups.flat()), kill2=new Set;
   for(const g of killedGroups)for(const i of families[g])kill2.add(i);
   for(let g=0;g<first.groups.length;g++)if(!killedGroups.has(g))kill2.add(first.groups[g][0]);
   for(const deleted of [kill1,kill2]){
     const remaining=ids.filter(x=>!deleted.has(x));
     if(remaining.some((x,i)=>remaining.slice(i+1).some(y=>aux(x,y))))throw Error("residual not paired");
   }
   if(kill2.size>x+y+2*s)throw Error("unit budget");
   let exact=0n;
   for(let S=0;S<(1<<n);S++){
     const independent=V.every(u=>!(S&(1<<u)) || !(P[u]&S));
     if(independent)exact+=4n**BigInt(n-bits(S)); 
   }
   const A=[[5,4,n],[24,25,m],[35,36,x],[29,30,y],[825,841,y],[49,48,y],[48,49,s]];
   if(compare(
       A.reduce((t,[v,w,e])=>mul(t,[BigInt(v)**BigInt(e),BigInt(w)**BigInt(e)]),[1n,1n]),
       [exact,4n**BigInt(n)]) < 0) throw Error("A bound");
   return {x,y,s};
  }

  const typeGraphs=[null,[],[[0,1]],[[0,1],[1,2]],[[0,1],[1,2],[2,3]]];
  const polys=[null,[5n,4n],[3n,2n],[29n,16n],[35n,16n]];
  let local=0, tight=0;
  for(let a=1;a<=4;a++)for(let b=a;b<=4;b++) {
   if(b<3)continue;
   for(let x=0;x<a;x++)for(let y=0;y<b;y++) {
     const edges=[...typeGraphs[a],...typeGraphs[b].map(([i,j])=>[i+a,j+a]),[x,y+a]];
     const n=a+b; let value=0n;
     for(let s=0;s<(1<<n);s++)if(!edges.some(([i,j])=>(s&(1<<i))&&(s&(1<<j))))value+=4n**BigInt(n-bits(s));
     const ratio=mul([value,4n**BigInt(n)],mul([polys[a][1],polys[a][0]],[polys[b][1],polys[b][0]]));
     const limit = a===3 || b===3 ? [825n,841n] : [48n,49n];
     if(compare(ratio,limit)>0)throw Error("second group factor");
     if(compare(ratio,[825n,841n])===0)tight++;
     local++;
   }
  }
  let seed=39513;
  function random(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
  let cases=0,cross=0,mixed=0,nested=0;
  function exercise(P){
   const {x,y,s}=check(closure(P));
   cases++;if(x)cross++;if(y)mixed++;if(s)nested++;
  }
  for(let n=1;n<=5;n++){
   const edges=[];
   for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j]);
   for(let S=0;S<(1<<edges.length);S++){
     const P=Array(n).fill(0);
     edges.forEach(([u,v],i)=>{if(S&(1<<i))P[v]|=1<<u;});
     exercise(P);
   }
  }
  for(let n=6;n<=10;n++)for(let trial=0;trial<150;trial++){
   const P=Array(n).fill(0);
   const div=2+random(8);
   for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)if(!random(div))P[v]|=1<<u;
   exercise(P);
  }
  return {cases,cross,mixed,nested,groupFactor:best.map(String),integerComparisons:5,local,tight};
}

console.log(replay());
