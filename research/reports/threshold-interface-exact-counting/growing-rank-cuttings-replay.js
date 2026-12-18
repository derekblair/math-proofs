"use strict";
function replay(){
  let seed=59460377;
  const rand=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>9)%n;
  const sgn=x=>x===0n?0:x<0n?-1:1;
  const gcd=(a,b)=>{while(b!==0n)[a,b]=[b,a%b];return a<0n?-a:a;};
  const point=(x,y,z=1n)=>{const g=gcd(gcd(x,y),z)*(z<0n?-1n:1n);return [x/g,y/g,z/g];};
  const value=(h,p)=>h[0]*p[0]+h[1]*p[1]+h[2]*p[2];
  const edge=(p,q,r)=>sgn((p[1]*q[2]-q[1]*p[2])*r[0]+(q[0]*p[2]-p[0]*q[2])*r[1]+(p[0]*q[1]-q[0]*p[1])*r[2]);
  const equal=(p,q)=>p.every((x,i)=>x===q[i]);
  const intersect=(h,p,q)=>{const a=value(h,p),b=value(h,q);return point(...p.map((x,i)=>a*q[i]-b*x));};
  const clip=(poly,h,dir)=>{
    const out=[];
    for(let i=0;i<poly.length;i++){
      const p=poly[i],q=poly[(i+1)%poly.length],a=dir*sgn(value(h,p)),b=dir*sgn(value(h,q));
      if(a>=0)out.push(p);
      if(a*b<0)out.push(intersect(h,p,q));
    }
    return out.filter((p,i)=>!i||!equal(p,out[i-1])).filter((p,i,a)=>i===0||i!==a.length-1||!equal(p,a[0]));
  };
  const cut=(sample)=>{
    let polys=[[point(-8n,-8n),point(8n,-8n),point(8n,8n),point(-8n,8n)]];
    for(const h of sample){
      polys=polys.flatMap(poly=>{
        const signs=poly.map(p=>sgn(value(h,p)));
        return signs.includes(-1)&&signs.includes(1)?[clip(poly,h,-1),clip(poly,h,1)]:[poly];
      });
    }
    return polys.flatMap(poly=>poly.slice(1,-1).map((p,i)=>[poly[0],p,poly[i+2]])).filter(v=>edge(...v)>0);
  };
  const locate=(p,triangles)=>{
    for(const v of triangles){
      const signs=v.map((x,i)=>edge(x,v[(i+1)%3],p));
      if(signs.some(x=>x<0))continue;
      let active=v;
      for(let i=0;i<3;i++)if(signs[i]===0)active=active.filter(x=>x===v[i]||x===v[(i+1)%3]);
      return active;
    }
    throw Error("lost point");
  };
  const classify=(h,v)=>{
    const signs=v.map(p=>sgn(value(h,p)));
    return signs.includes(-1)&&signs.includes(1)?null:(signs.find(x=>x!==0)??0);
  };
  const out={fixtures:0,inadequateFirstPasses:0,certifiedTables:0,signs:0,zeroSigns:0,exceptionalPairs:0,pointFaces:0,edgeFaces:0,duplicateColumns:0,cutoffChecks:0};
  for(let f=0;f<100;f++){
    const lines=[];
    while(lines.length<18){
      const next=[BigInt(rand(11)-5),BigInt(rand(11)-5),BigInt(rand(15)-7)];
      if(next[0]!==0n||next[1]!==0n)lines.push(next);
    }
    lines.push(lines[0],lines[1]);out.duplicateColumns+=2;
    const points=[[0n,0n,1n],...Array.from({length:22},()=>point(BigInt(rand(13)-6),BigInt(rand(13)-6)))];
    const shuffled=lines.map((_,i)=>i);
    for(let i=shuffled.length-1;i>=1;i--){const j=rand(i+1);[shuffled[i],shuffled[j]]=[shuffled[j],shuffled[i]];}
    let cert=null;
    for(const count of [2,5,9,14,20]){
      const triangles=cut(shuffled.slice(0,count).map(i=>lines[i]));
      const cells=points.map(p=>locate(p,triangles));
      const labels=cells.map(v=>lines.map(h=>classify(h,v)));
      if(labels.some(row=>row.filter(x=>x===null).length>3)){
        out.inadequateFirstPasses+=+(count===2);continue;
      }
      cert={labels,cells};break;
    }
    if(!cert)throw Error("all-hyperplane cutting exceeded conflict cap");
    for(let i=0;i<points.length;i++){
      out.pointFaces+=+(cert.cells[i].length===1);out.edgeFaces+=+(cert.cells[i].length===2);
      for(let j=0;j<lines.length;j++){
        const exact=sgn(value(lines[j],points[i])), claimed=cert.labels[i][j];
        if(claimed!==null&&claimed!==exact)throw Error("affine sign");
        out.signs++;out.zeroSigns+=+(exact===0);out.exceptionalPairs+=+(claimed===null);
      }
    }
    if(cert.labels.flat().filter(x=>x===null).length>3*points.length)throw Error("exception bound");
    out.fixtures++;out.certifiedTables++;
  }
  for(const U of [2**31,2**39,2**46,2**50])for(const D of [2,5,32,256,1024])for(const r of [1,4,12,200]){
    const u=Math.floor(U/(65536*(D+1)*(r+1))),v=Math.floor(u/(2*Math.max(2,r)));
    const m=Math.ceil((1+5*(D+1)*r)*u/2);
    const ell=Math.ceil(Math.log2(16*(D+1)*(r+2)));
    const t=Math.floor(v/(256*ell));
    const h=32*m;
    if(t<2||u<32*Math.log2(D+2)||u<4*r)continue;
    if(h>U/100||9*m/(h-m+1)>=1/3||t*Math.log2(9*Math.E*m/t)>v/8||v*r+r>u||Math.floor(t/4)>v)throw Error("parameter budget");
    out.cutoffChecks++;
  }
  return out;
}
console.log(JSON.stringify(replay()));
