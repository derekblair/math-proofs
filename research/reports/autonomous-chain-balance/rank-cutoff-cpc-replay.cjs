
let seed=991872;function rand(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n}
const edges=n=>{const a=Array(n).fill(0);for(let j=1;j<n;j++)for(let i=0;i<j;i++)if(rand(7)<2)a[j]|=1<<i;return a};
const ew=(P,fn)=>{const n=P.length,w=[];function go(m){if(m===(1<<n)-1){fn(w);return;}for(let i=0;i<n;i++)if(!(m&(1<<i))&&(P[i]&m)===P[i]){w.push(i);go(m|1<<i);w.pop();}}go(0)};
const key=(...v)=>v.join(','),inc=(M,k,v=1)=>M.set(k,(M.get(k)||0)+v),le=(u,v)=>u.every((x,j)=>x<=v[j]),eq=(u,v)=>u.every((x,j)=>x===v[j]);
let fixtures=0,rejected=0,nontrivial=0,variable=0,counts=0,minors=0,hchecks=0,strict=0;
for(let t=0;t<4500;t++){
 const q=2+rand(5),c=1+rand(3),y=rand(q);let x=rand(q);while(x===y)x=rand(q);const Q=edges(q),C=edges(c);let T=1<<y;for(let j=0;j<q;j++)if(rand(3)===0)T|=1<<j;
 const P=Q.concat(C.map(m=>(m<<q)|T));let cut=Array(q+1).fill(-1),K=Array.from({length:q+1},()=>new Map());let good=true;
 ew(Q,w=>{let i=w.indexOf(y)+1,k=i-w.indexOf(x)-1;if(k<=0)return;let h=0;for(let j=0;j<q;j++)if(T&(1<<j))h=Math.max(h,w.indexOf(j)+1);if(cut[i]>=0&&cut[i]!==h)good=false;cut[i]=h;inc(K[i],k)});
 let I=Array.from({length:q},(_,i)=>i+1).filter(i=>cut[i]>=0);
 for(let i of I)for(let j of I)if(i<j&&(cut[i]>cut[j]||cut[j]-cut[i]>j-i))good=false;
 if(!good||!I.length){rejected++;continue;} fixtures++;nontrivial+=I.some(i=>cut[i]>i);variable+=new Set(I.map(i=>cut[i]-i)).size>1;
 let z=rand(c),D=Array.from({length:q},()=>Array(q+c+1).fill(0));for(let n=0;n<q;n++){let Q1=C.slice();for(let j=0;j<n;j++)Q1.push(j?1<<(c+j-1):0);ew(Q1,w=>D[n][w.indexOf(z)+1]++);}
 const H=(i,l)=>D[q-cut[i]][l-cut[i]+i]||0,F=new Map(),Pred=new Map();
 ew(P,w=>{let k=w.indexOf(y)-w.indexOf(x),l=w.indexOf(q+z)-w.indexOf(y);if(k>0&&l>0)inc(F,key(k,l));});
 for(let i of I)for(let [k,n] of K[i])for(let l=1;l<q+c;l++){let v=H(i,l);if(v)inc(Pred,key(k,l),n*v);}
 for(let k=1;k<q;k++)for(let l=1;l<q+c;l++){counts++;if((F.get(key(k,l))||0)!==(Pred.get(key(k,l))||0))throw Error('formula');}
 for(let i of I)for(let j of I)if(i<j)for(let l=1;l<q+c;l++)for(let L=l+1;L<q+c;L++){hchecks++;if(H(j,l)*H(i,L)<H(i,l)*H(j,L))throw Error('H');}
 for(let k=1;k<q;k++)for(let K1=k+1;K1<q;K1++)for(let l=1;l<q+c;l++)for(let L=l+1;L<q+c;L++){minors++;let h=(k,l)=>F.get(key(k,l))||0,A=h(K1,l)*h(k,L),B=h(k,l)*h(K1,L);if(A<B)throw Error('CPC');strict+=A>B;}
}
console.log(JSON.stringify({fixtures,rejected,nontrivial,variable,counts,minors,hchecks,strict}));
