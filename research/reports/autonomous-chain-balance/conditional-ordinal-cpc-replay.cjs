
let seed=985142;const rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n};
const edges=n=>{const a=Array(n).fill(0);for(let j=1;j<n;j++)for(let i=0;i<j;i++)if(rand(7)<2)a[j]|=1<<i;return a};
const closure=pre=>{let q=pre.slice();for(let k=0;k<q.length;k++)for(let j=0;j<q.length;j++)if(q[j]&(1<<k))q[j]|=q[k];return q}
const enumWords=(pre,F)=>{const n=pre.length,full=(1<<n)-1,word=[];function go(mask){if(mask===full){F(word);return;}for(let j=0;j<n;j++)if(!(mask&(1<<j))&&(pre[j]&mask)===pre[j]){word.push(j);go(mask|(1<<j));word.pop();}}go(0)};
const count=(P,x,y,z)=>{let F=Array.from({length:P.length+1},()=>Array(P.length+1).fill(0));enumWords(P,w=>{let k=w.indexOf(y)-w.indexOf(x),l=w.indexOf(z)-w.indexOf(y);if(k>0&&l>0)F[k][l]++});return F}
const comps=p=>{let n=p.length,V=new Set(Array.from({length:n},(_,i)=>i)),C=[];while(V.size){let v=V.values().next().value,VV=[v];V.delete(v);for(let u of VV)for(let w of V)if(!(p[u]&(1<<w))&&!(p[w]&(1<<u))){V.delete(w);VV.push(w);}C.push(VV);}return C.sort((A,B)=>p[B[0]]&(1<<A[0])?-1:1);};
let midpoint=0,midEq=0,midMinors=0,midStrict=0,conditional=0,invalid=0,split=0,same=0,componentEq=0,conditionalMinors=0,newSplit=0;
for(let t=0;t<2400;t++){
 const n=2+rand(7),Q=closure(edges(n));let x=rand(n),z=rand(n);while(x===z)z=rand(n);if(Q[x]&(1<<z))[x,z]=[z,x];let y=n;let P=Q.slice();let pre=Q[x]|(1<<x);let py=0;for(let v=0;v<n;v++)if((pre&(1<<v))&&rand(2))py|=1<<v;P.push(py);for(let v=0;v<n;v++)if((v===z||Q[v]&(1<<z))&&rand(2))P[v]|=1<<y;
 let N=Array(n+1).fill(0),F=count(P,x,y,z);enumWords(Q,w=>{const d=w.indexOf(z)-w.indexOf(x);if(d>0)N[d]++});
 for(let k=1;k<=n;k++)for(let l=1;l<=n;l++){midEq++;if(F[k][l]!=(N[k+l-1]||0))throw Error('count');}
 for(let k=1;k<n;k++)for(let l=1;l<n;l++){midMinors++;let L=F[k+1][l]*F[k][l+1],R=F[k][l]*F[k+1][l+1];if(L<R)throw Error('mid CPC');midStrict+=L>R;}
 midpoint++;
 const m=3+rand(6),H=closure(edges(m));let xx=rand(m),yy=rand(m),zz=rand(m);while(yy===xx)yy=rand(m);while(zz===xx||zz===yy)zz=rand(m);let HC=H.slice();HC[yy]|=1<<xx;HC[zz]|=1<<yy;HC=closure(HC);if(HC.some((p,j)=>p&(1<<j))){invalid++;continue;}conditional++;
 let B=comps(HC),idx=V=>B.findIndex(b=>b.includes(V)),Xi=idx(xx),Yi=idx(yy),Zi=idx(zz);if(!(Xi<=Yi&&Yi<=Zi))throw Error('component order');
 const F0=count(H,xx,yy,zz),F1=count(HC,xx,yy,zz);
 for(let k=1;k<m;k++)for(let l=1;l<m;l++){componentEq++;if(F0[k][l]!==F1[k][l])throw Error('conditioning');}
 if(Xi<Zi){split++;if(comps(H).length===1)newSplit++;for(let k=1;k<m;k++)for(let l=1;l<m;l++){conditionalMinors++;if(F1[k+1][l]*F1[k][l+1]<F1[k][l]*F1[k+1][l+1])throw Error('split CPC');}}
 else if(B.length>1){same++;let A=B[Xi],V=new Map(A.map((v,j)=>[v,j])),T=A.map(v=>A.reduce((mask,u,j)=>mask|((HC[v]&(1<<u))?1<<j:0),0));let e=1;for(let W of B)if(W!==A){let nw=0;enumWords(W.map(v=>W.reduce((mask,u,j)=>mask|((HC[v]&(1<<u))?1<<j:0),0)),()=>nw++);e*=nw;}let G=count(T,V.get(xx),V.get(yy),V.get(zz));for(let k=1;k<m;k++)for(let l=1;l<m;l++){componentEq++;if(F1[k][l]!==e*(G[k]?.[l]||0))throw Error('factor');}}
}
console.log(JSON.stringify({midpoint,midEq,midMinors,midStrict,conditional,invalid,split,same,newSplit,componentEq,conditionalMinors}));
