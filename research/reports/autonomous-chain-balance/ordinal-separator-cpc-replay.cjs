
let seed=812611;const rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n};
const edges=n=>{const a=Array(n).fill(0);for(let j=1;j<n;j++)for(let i=0;i<j;i++)if(rand(7)<2)a[j]|=1<<i;return a};
const enumWords=(pre,F)=>{const n=pre.length,full=(1<<n)-1,word=[];function go(mask){if(mask===full){F(word);return;}for(let j=0;j<n;j++)if(!(mask&(1<<j))&&(pre[j]&mask)===pre[j]){word.push(j);go(mask|(1<<j));word.pop();}}go(0)};
let fixtures=0,equalities=0,minors=0,strict=0,bothOrder=0,rankVar=0,mayCross=0,lc=0;
for(let t=0;t<2500;t++){
 let a=1+rand(5),q=2+rand(6),x=rand(a),y=rand(q),z=rand(q);while(y===z)z=rand(q);
 const A=edges(a),Q=edges(q),P=A.concat(Q.map(m=>(m<<a)|((1<<a)-1)));
 const W=Array(a+1).fill(0),C=Array.from({length:q+1},()=>Array(q+1).fill(0)),F=Array.from({length:a+q},()=>Array(q+1).fill(0));
 enumWords(A,w=>W[w.indexOf(x)+1]++);
 enumWords(Q,w=>{const i=w.indexOf(y)+1,l=w.indexOf(z)-w.indexOf(y);if(l>0)C[i][l]++});
 enumWords(P,w=>{const k=w.indexOf(y+a)-w.indexOf(x),l=w.indexOf(z+a)-w.indexOf(y+a);if(k>0&&l>0)F[k][l]++});
 if(W.filter(v=>v).length>1)rankVar++;
 for(let r=1;r<a;r++){lc++;if(W[r]*W[r]<W[r-1]*W[r+1])throw Error('LC');}
 for(let k=1;k<a+q;k++)for(let l=1;l<q;l++){let value=0;for(let i=1;i<=q;i++)value+=(W[a+i-k]||0)*C[i][l];equalities++;if(value!==F[k][l])throw Error(JSON.stringify({a,q,x,y,z,A,Q,k,l,value,F:F[k][l]}));}
 for(let k=1;k<a+q;k++)for(let K=k+1;K<a+q;K++)for(let l=1;l<q;l++)for(let L=l+1;L<q;L++){minors++;let left=F[K][l]*F[k][L],right=F[k][l]*F[K][L];if(left<right)throw Error('CPC');strict+=left>right;}
 fixtures++;
}
console.log(JSON.stringify({fixtures,equalities,minors,strict,rankVar,lc}));
