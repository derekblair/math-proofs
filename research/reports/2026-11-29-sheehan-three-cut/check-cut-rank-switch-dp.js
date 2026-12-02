'use strict';
// Direct literal-column enumeration versus cut-local representative DP.
let seed=173896,rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n};
const basis=(vs,d)=>{const p=Array(d).fill(0);for(let x of vs)for(let i=d-1;i>=0&&x;i--)if(x>>i&1){if(p[i])x^=p[i];else{p[i]=x;break}} return p.filter(Boolean)};
function coord(v,B,d){const p=Array(d).fill(0),q=p.slice();for(let j=0;j<B.length;j++){let x=B[j],y=1<<j;for(let i=d-1;i>=0&&x;i--)if(x>>i&1){if(p[i]){x^=p[i];y^=q[i]}else{p[i]=x;q[i]=y;break}}}let z=0;for(let i=d-1;i>=0;i--) if(v>>i&1){if(!p[i])return null;v^=p[i];z^=q[i]}return z}
const span=(sel,n)=>basis(sel.flatMap(g=>g.options.flatMap(o=>o.cols)),n);
function intersection(A,B,n){const joined=A.concat(B),p=new Array(n).fill(0),q=p.slice(),w=[];for(let i=0;i<joined.length;i++){let x=joined[i],z=1<<i;while(x){const j=31-Math.clz32(x);if(!p[j]){p[j]=x;q[j]=z;break}x^=p[j];z^=q[j]}if(!x){let u=0;for(let j=0;j<A.length;j++)if(z>>j&1)u^=A[j];if(u)w.push(u)}}return basis(w,n)}
let attempts=0,discard=0,width=0,tests=0,nodeCount=0;
function dp(G,n,t,requireNonempty){
 const sel=t.ids.map(i=>G[i]),out=G.filter((_,i)=>!t.ids.includes(i));
 const U=span(sel,n),V=span(out,n),B=intersection(U,V,n);width=Math.max(width,B.length);
 const E=B.slice();for(const u of U)if(coord(u,E,n)===null)E.push(u);
 const p=E.length-B.length, priv=((1<<p)-1)<<B.length;
 function compress(candidates){const groups=new Map(),ret=[];for(const c of candidates.sort((a,b)=>a.w-b.w)){
   attempts++;const k=c.cols.length,j=k-p;if(j<0||j>B.length)continue;
   const C=c.cols.map(v=>coord(v,E,n));if(C.some(v=>v===null))throw Error('coordinate');
   let blade=0n;
   for(let s=0;s<1<<B.length;s++){let x=s,l=0;while(x){x&=x-1;l++}if(l===j&&basis(C.map(u=>u&(s|priv)),E.length).length===k)blade|=1n<<BigInt(s)}
   let key=k+':'+(requireNonempty?c.used:0);
   if(!groups.has(key))groups.set(key,new Map());
   let Q=groups.get(key);
   while(blade){const bit=blade&-blade;if(Q.has(bit))blade^=Q.get(bit);else{Q.set(bit,blade);ret.push(c);break}}
   if(!blade)discard++;
 }return ret;}
 nodeCount++;
 if(t.ids.length===1)return compress(sel[0].options.slice());
 const a=dp(G,n,t.l,requireNonempty),b=dp(G,n,t.r,requireNonempty);
 return compress(a.flatMap(x=>b.map(y=>({cols:x.cols.concat(y.cols),used:x.used||y.used,w:x.w+y.w}))));
}
function tree(ids){if(ids.length===1)return {ids};const k=1+rand(ids.length-1);return {ids,l:tree(ids.slice(0,k)),r:tree(ids.slice(k))}}
function brute(G,n,non){let best=Infinity;const walk=(i,cols,w,u)=>{if(i===G.length){tests++;if(cols.length===n&&(!non||u)&&basis(cols,n).length===n)best=Math.min(best,w);return}for(const o of G[i].options)walk(i+1,cols.concat(o.cols),w+o.w,u||o.used)};walk(0,[],0,false);return best}
function shuffle(xs){for(let i=xs.length-1;i;i--){const j=rand(i+1);[xs[i],xs[j]]=[xs[j],xs[i]]}return xs}
for(let it=0;it<660;it++){
 const n=2+rand(9),ids=shuffle(Array.from({length:n},(_,i)=>i)),G=[];
 if(it<440){
   const A=Array.from({length:n},()=>0),h=1+rand(3),u=A.map(()=>rand(1<<h));for(let i=0;i<n;i++)for(let j=i;j<n;j++){
     let z=u[i]&u[j],b=0;while(z){z&=z-1;b^=1}
     const a=it%3===0?rand(2):b^(i===j||j-i===1?rand(2):0);
     if(a){A[i]|=1<<j;A[j]|=1<<i}
   }
   while(ids.length){const S=ids.splice(0,1+rand(3)), cost=rand(51)-25,mode=rand(9); const g={options:[]};
    if(mode!==0)g.options.push({cols:S.map(i=>1<<i),used:false,w:0});
    if(mode!==1)g.options.push({cols:S.map(i=>A[i]),used:true,w:cost});
    G.push(g);
    }
 }else{
   const m=2+rand(6);for(let i=0;i<m;i++){
    let o=[{cols:[1<<(i%n)],used:false,w:0}];
    for(let j=0;j<1+rand(3);j++)o.push({cols:Array.from({length:rand(4)},()=>rand(1<<n)),used:true,w:rand(51)-25});
    G.push({options:o});
   }
   // Preserve the ambient premise sum all U=F^n even if the random columns are deficient.
   if(span(G,n).length<n){it--;continue}
 }
 const ts=tree(shuffle(G.map((_,i)=>i)));
 for(const non of [true,false]){
   const ref=brute(G,n,non),ans=Math.min(Infinity,...dp(G,n,ts,non).filter(o=>!non||o.used).map(o=>o.w));
   if(ans!==ref)throw Error(JSON.stringify({it,ref,ans,G,ts}));
 }
}

for(const n of [8,10,12,14]){
 const G=Array.from({length:n},(_,i)=>({options:[{cols:[1<<i],used:false,w:0},{cols:[(i?1<<(i-1):0)|(i+1<n?1<<(i+1):0)],used:true,w:-1}]}));
 const t=i=>i===0?{ids:[0]}:{ids:Array.from({length:i+1},(_,j)=>j),l:t(i-1),r:{ids:[i]}};
 const ref=brute(G,n,true),ans=Math.min(Infinity,...dp(G,n,t(n-1),true).filter(o=>o.used).map(o=>o.w));
 if(ref!==-n||ans!==ref||basis(G.map(g=>g.options[1].cols[0]),n).length!==n)throw Error('path-rank separation '+n);
}
console.log(JSON.stringify({fixtures:664,optima:1324,tests,attempts,discard,width,nodeCount}));