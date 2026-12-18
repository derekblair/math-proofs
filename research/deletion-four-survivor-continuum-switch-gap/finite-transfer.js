function finiteConsequence(){
 const n=2000000,d=rat(6,n);
 const lip=u=>mul(u,sub(add(one,ln(rat(15))),ln(u)));
 let maxQ=z,minQ=one; // compare exact scaled representations outward
 const qp=Zq.map((v,i)=>rat(v,1e9*sizes[i]));
 maxQ=[mx(qp.map(a=>a[0])),mx(qp.map(a=>a[1]))];
 minQ=[mn(qp.map(a=>a[0])),mn(qp.map(a=>a[1]))];
 const rad=add(add(rat(120255,100000),lip(d)),mul(d,ln(div(maxQ,minQ))));
 const ws=rat(454488,1000000),wa=rat(10550,1000000);
 const ds=rat(10,n),da=rat(23,n);
 const avg=add(mul(ws,ds),mul(wa,da));
 const loss=add(lip(avg),add(mul(ws,lip(ds)),mul(wa,lip(da))));
 const I=lower().I.map(BigInt),low=sub(I,loss);
 if(rad[1]>=rat(120265,100000)[0]||low[0]<=rat(12027,10000)[1])throw Error("finite tail transfer");
 return {n,rad:rad.map(String),low:low.map(String),loss:loss.map(String)};
}
console.log(JSON.stringify(finiteConsequence()));
