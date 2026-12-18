
let seed=729112;function rand(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n}
const edges=n=>{const a=Array(n).fill(0);for(let j=1;j<n;j++)for(let i=0;i<j;i++)if(rand(7)<2)a[j]|=1<<i;return a};
const ewords=(P,fn)=>{const n=P.length,full=(1<<n)-1,w=[];function go(m){if(m===full){fn(w);return;}for(let i=0;i<n;i++)if(!(m&(1<<i))&&(P[i]&m)===P[i]){w.push(i);go(m|1<<i);w.pop();}}go(0)};
const key=(...v)=>v.join(','),inc=(M,k,v=1)=>M.set(k,(M.get(k)||0)+v),le=(u,v)=>u.every((x,j)=>x<=v[j]),eq=(u,v)=>u.every((x,j)=>x===v[j]);
let fixtures=0,multi=0,counts=0,cross=0,strict=0,changed=0,kchecks=0,cchecks=0,varRank=0;
for(let t=0;t<2000;t++){
 const q=2+rand(5),c=1+rand(4),y=rand(q);const Q=edges(q),C=edges(c),P=Q.concat(C.map(m=>(m<<q)|(1<<y)));
 let us=[rand(q)],vs=[rand(c)];while(us[0]===y)us[0]=rand(q);if(t%2===0&&q>=3){let v=rand(q);while(v===us[0]||v===y)v=rand(q);us.push(v)}if(t%3===0&&c>=2){let v=rand(c);while(v===vs[0])v=rand(c);vs.push(v)}if(us.length+vs.length>2)multi++;
 let K=Array.from({length:q+1},()=>new Map()),D=Array.from({length:q+1},()=>new Map()),F=new Map(),Pred=new Map(),ys=new Set();
 ewords(Q,w=>{let j=w.indexOf(y),i=j+1,u=us.map(z=>j-w.indexOf(z));ys.add(i);if(u.every(k=>k>0))inc(K[i],key(...u));});if(ys.size>1)varRank++;
 for(let n=0;n<q;n++){let PP=C.slice();for(let j=0;j<n;j++)PP.push(j?1<<(c+j-1):0);ewords(PP,w=>inc(D[n],key(...vs.map(i=>w.indexOf(i)+1))));}
 ewords(P,w=>{let j=w.indexOf(y),u=us.map(i=>j-w.indexOf(i)),v=vs.map(i=>w.indexOf(q+i)-j);if(u.every(k=>k>0)&&v.every(k=>k>0))inc(F,key(...u,...v));});
 for(let i=1;i<=q;i++)for(let [u,F1] of K[i])for(let [v,F2] of D[q-i])inc(Pred,u+','+v,F1*F2);
 for(let k of new Set([...F.keys(),...Pred.keys()])){counts++;if((F.get(k)||0)!==(Pred.get(k)||0))throw Error(JSON.stringify({q,c,y,us,vs,k,P,F:F.get(k),Pred:Pred.get(k)}))}
 let U=[...new Set(K.flatMap(K=>[...K.keys()]))].map(k=>k.split(',').map(Number)),V=[...new Set(D.flatMap(D=>[...D.keys()]))].map(k=>k.split(',').map(Number));const h=(M,v)=>M.get(key(...v))||0;
 for(let i=1;i<q;i++)for(let I=i+1;I<=q;I++)for(let u of U)for(let U1 of U)if(le(u,U1)&&!eq(u,U1)){kchecks++;if(h(K[i],u)*h(K[I],U1)<h(K[i],U1)*h(K[I],u))throw Error('prefix');}
 for(let n=0;n<q-1;n++)for(let N=n+1;N<q;N++)for(let v of V)for(let V1 of V)if(le(v,V1)&&!eq(v,V1)){cchecks++;if(h(D[n],v)*h(D[N],V1)<h(D[n],V1)*h(D[N],v))throw Error('suffix');}
 for(let u of U)for(let U1 of U)if(le(u,U1)&&!eq(u,U1))for(let v of V)for(let V1 of V)if(le(v,V1)&&!eq(v,V1)){let L=h(F,[...U1,...v])*h(F,[...u,...V1]),R=h(F,[...u,...v])*h(F,[...U1,...V1]);cross++;strict+=L>R;if(us.length===2&&(u[0]<u[1])!==(U1[0]<U1[1])||vs.length===2&&(v[0]<v[1])!==(V1[0]<V1[1]))changed++;if(L<R)throw Error('CPC');}
 fixtures++;
}
console.log(JSON.stringify({fixtures,multi,varRank,counts,cross,strict,changed,kchecks,cchecks}));
