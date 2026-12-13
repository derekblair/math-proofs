// Independent literal tree-ball control; never uses the orbit generator.
let seed=2718281828; function pick(k){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%k;}
let cases=0,withD=0,withoutD=0;
for(let a=0;a<=2;a++)for(let b=a;b<=2;b++)for(let c=b;c<=2;c++)for(let rep=0;rep<200;rep++){
 const T=[a,b,c],G=[[]],D=[0],side=[0],records=[];
 let special=false;
 const make=(def,par)=>{const j=G.length;G.push([]);D.push(def);side.push(1-side[par]);G[j].push(par);G[par].push(j);return j;};
 for(const k of T){
  const l=make(0,0);
  for(let j=0;j<2;j++){
   const def=j<k, y=make(Number(def),l);
   let incoming=def?1:k,mates=[],on=0;
   for(let z=0;z<(def?1:2);z++){
    const useD=!def&&!special&&pick(3)===0;
    if(useD){special=true;on=1;make(0,make(0,y));continue;}
    const l2=make(0,y),h=def?1+pick(3):pick(3);
    for(let q=0;q<2;q++)make(Number(q<h-Number(def)),l2);
    mates.push(h);
   }
   records.push({k,incoming,on,mates,def});
  }
 }
 const d=a+b+c,g=records.reduce((q,row)=>q+row.on,0),j=T.filter(x=>x===1).length;
 const cube=r=>r.incoming+r.mates.reduce((q,x)=>q+x,0);
 let formula=records.reduce((q,r)=>q+(r.def?r.mates[0]:cube(r)),0)-j;
 const literal=G.map((_,k)=>k).filter(x=>side[x]===0);
 const actual=literal.reduce((q,x)=>q+D[x],0);
 if(literal.length!==31-2*d-g||actual!==formula)throw [T,d,g,literal.length,actual,formula,records];
 const z=T.filter(x=>x===0).length;let resources=0;
 const zeros=records.slice(0,2*z);for(let i=0;i<zeros.length;i+=2){
   const y=zeros[i],v=zeros[i+1],ons=y.on+v.on;
   const eps=d+cube(y)+cube(v)+2*ons-5;
   resources+=eps-ons;
 }
 for(const r of records)if(r.def)resources+=r.mates[0]-1;else if(r.k===1)resources+=cube(r)-2+r.on;
 const centered=z*(5-d)+j+d+resources-g;
 if(centered!==actual)throw [T,centered,actual];
 cases++;if(g)withD++;else withoutD++;
}
console.log(JSON.stringify({cases,withD,withoutD}));
