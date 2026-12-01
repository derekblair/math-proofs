console.log(JSON.stringify((() => {
  let seed=0x4e445254;
  const rand=n=>(seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n;
  const pop=x=>{let s=0;while(x){x&=x-1;s++;}return s};
  const score=(row,z)=>row.reduce((s,v,i)=>s+v*((z>>i)&1),0);
  const subs=(j,f)=>{let u=j;for(;;){f(u);if(u===0)break;u=(u-1)&j}};
  let checks=0, individual=0, overflowCases=0, truncFailures=0, widthZeroChecks=0;
  for(let tr=0;tr<108;tr++){
    const a=1+tr%4,b=1+(tr>>2)%4,m=1+(tr>>4)%7,M=1<<m,N=1<<b;
    const rows=Array.from({length:m},()=>[Array.from({length:a},()=>rand(9)-4),Array.from({length:b},()=>rand(9)-4),rand(13)-6]);
    const pts=Array.from({length:N},(_,y)=>rows.map(g=>score(g[1],y)));
    const coords=rows.map((g,j)=>Array.from(new Set(pts.map(p=>p[j]))).sort((u,v)=>u-v));
    const rk=pts.map(p=>p.map((z,j)=>coords[j].indexOf(z)));
    const Jarr=Array.from({length:M},(_,j)=>Array.from({length:m},(_,i)=>i).filter(i=>(j>>i)&1));
    function eachBox(q,j,key,f){if(j===q.length)f(key);else for(const z of q[j])eachBox(q,j+1,key+z+"|",f)}
    function cover(l,h){let q=[];while(l<h){let j=0;while(l%(2**(j+1))===0&&l+2**(j+1)<=h)j++;q.push(j+":"+(l>>j));l+=2**j}return q}
    const index=Jarr.map(js=>{let map=new Map();rk.forEach((p,y)=>eachBox(js.map(j=>Array.from({length:b+1},(_,s)=>s+":"+(p[j]>>s))),0,"",k=>{let z=map.get(k);if(!z){z=[];map.set(k,z)}z.push(y)}));return map});
    for(let x=0;x<1<<a;x++){
      let top=Array.from({length:M},()=>rand(7)%2),beta=rand(M),
          cut=rows.map(g=>g[2]-score(g[0],x)),
          E=pts.map(p=>p.reduce((s,v,j)=>s|((+(v>=cut[j])^((beta>>j)&1))<<j),0)),
          want=E.reduce((s,e)=>s+top[e^beta],0);
      let coeff=Jarr.map((js,j)=>{let out=0;subs(j,u=>out+=((pop(j^u)&1)?-1:1)*top[u^beta]);return out});
      const answer=Jarr.map((js,j)=>{
        let got=[], pp=js.map(i=>{let c=coords[i].findIndex(z=>z>=cut[i]);if(c<0)c=coords[i].length;
          return (beta>>i)&1?cover(0,c):cover(c,coords[i].length)});
        eachBox(pp,0,"",k=>{for(let y of (index[j].get(k)||[]))got.push(y)});
        got.sort((u,v)=>u-v);
        let exp=E.map((e,y)=>(e&j)===j?y:-1).filter(y=>y>=0);
        if(got.join()!==exp.join())throw Error("orthant mismatch");
        individual++;return got;
      });
      for(let t=0;t<=m;t++){
        let trunc=0,W=0,ex=new Set();
        for(let j=0;j<M;j++){let s=Jarr[j].length;if(s<=t)trunc+=coeff[j]*answer[j].length;if(s===t+1){W+=answer[j].length;for(let y of answer[j])ex.add(y)}}
        let exact=trunc,expectedE=E.filter(z=>pop(z)>t).length;
        if(expectedE!==ex.size)throw Error("exception support mismatch");
        for(let y of ex){let v=0;subs(E[y],u=>{if(pop(u)<=t)v+=coeff[u]});exact+=top[E[y]^beta]-v}
        if(exact!==want)throw Error("exact scalar failure");
        checks++;if(t===0)widthZeroChecks++;if(W)overflowCases++;if(trunc!==want)truncFailures++;
      }
    }
  }
  return {checks,individual,overflowCases,truncFailures,widthZeroChecks};
})()));
