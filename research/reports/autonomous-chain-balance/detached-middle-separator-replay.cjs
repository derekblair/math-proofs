
let seed=714011;function rand(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n}
const edges=n=>{const a=Array(n).fill(0);for(let j=1;j<n;j++)for(let i=0;i<j;i++)if(rand(7)<2)a[j]|=1<<i;return a};
const ewords=(P,fn)=>{const n=P.length,full=(1<<n)-1,w=[];let e=0;function go(m){if(m===full){fn(w);e++;return;}for(let i=0;i<n;i++)if(!(m&(1<<i))&&(P[i]&m)===P[i]){w.push(i);go(m|1<<i);w.pop();}}go(0);return e};
const key=(...v)=>v.join(','),inc=(M,k,v=1)=>M.set(k,(M.get(k)||0)+v);
const arr=m=>[...m.keys()].map(k=>k.split(',').map(Number));
const le=(u,v)=>u.every((x,j)=>x<=v[j]),eq=(u,v)=>u.every((x,j)=>x===v[j]);
let fixtures=0,multi=0,counts=0,cross=0,strict=0,changed=0,kchecks=0,cchecks=0;
for(let t=0;t<1800;t++){
 const a=1+rand(4),b=rand(3),c=1+rand(4),y=a+b,N=a+b+c+1;const A=edges(a),B=edges(b),C=edges(c),P=A.concat(B.map(m=>m<<a));P.push(((1<<b)-1)<<a);const P0=P.slice();for(let j=0;j<c;j++)P.push((C[j]<<(y+1))|(((1<<(b+1))-1)<<a));
 let us=[rand(a+b)],vs=[rand(c)];if(t%2===0&&a+b>=2){let v=rand(a+b);while(v===us[0])v=rand(a+b);us.push(v)}if(t%3===0&&c>=2){let v=rand(c);while(v===vs[0])v=rand(c);vs.push(v)}if(us.length+vs.length>2)multi++;
 let K=Array.from({length:a+1},()=>new Map()),D=Array.from({length:a+1},()=>new Map()),F=new Map(),Pred=new Map();
 ewords(P0,w=>{let j=w.indexOf(y),s=j-b,u=us.map(i=>j-w.indexOf(i));if(u.every(k=>k>0))inc(K[s],key(...u));});
 for(let n=0;n<=a;n++){let PP=C.slice();for(let j=0;j<n;j++)PP.push(j?1<<(c+j-1):0);ewords(PP,w=>inc(D[n],key(...vs.map(i=>w.indexOf(i)+1))));}
 ewords(P,w=>{let j=w.indexOf(y),u=us.map(i=>j-w.indexOf(i)),v=vs.map(i=>w.indexOf(y+1+i)-j);if(u.every(k=>k>0)&&v.every(k=>k>0))inc(F,key(...u,...v));});
 for(let s=0;s<=a;s++)for(let [u,F1] of K[s])for(let [v,F2] of D[a-s])inc(Pred,u+','+v,F1*F2);
 for(let k of new Set([...F.keys(),...Pred.keys()])){counts++;if((F.get(k)||0)!==(Pred.get(k)||0))throw Error(JSON.stringify({a,b,c,us,vs,k,P,F:F.get(k),Pred:Pred.get(k)}))}
 let U=[...new Set(K.flatMap(K=>[...K.keys()]))].map(k=>k.split(',').map(Number)),V=[...new Set(D.flatMap(D=>[...D.keys()]))].map(k=>k.split(',').map(Number));const h=(M,v)=>M.get(key(...v))||0;
 for(let s=0;s<a;s++)for(let S=s+1;S<=a;S++){for(let u of U)for(let U1 of U)if(le(u,U1)&&!eq(u,U1)){kchecks++;if(h(K[s],u)*h(K[S],U1)<h(K[s],U1)*h(K[S],u))throw Error('prefix');}for(let v of V)for(let V1 of V)if(le(v,V1)&&!eq(v,V1)){cchecks++;if(h(D[s],v)*h(D[S],V1)<h(D[s],V1)*h(D[S],v))throw Error('suffix');}}
 for(let u of U)for(let U1 of U)if(le(u,U1)&&!eq(u,U1))for(let v of V)for(let V1 of V)if(le(v,V1)&&!eq(v,V1)){let L=h(F,[...U1,...v])*h(F,[...u,...V1]),R=h(F,[...u,...v])*h(F,[...U1,...V1]);cross++;strict+=L>R;if(us.length===2&&(u[0]<u[1])!==(U1[0]<U1[1])||vs.length===2&&(v[0]<v[1])!==(V1[0]<V1[1]))changed++;if(L<R)throw Error('CPC');}
 fixtures++;
}
console.log(JSON.stringify({fixtures,multi,counts,cross,strict,changed,kchecks,cchecks}));
