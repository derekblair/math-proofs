
let seed=148174;const rand=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n);const bin=(n,k)=>{if(n<0||k<0||k>n)return 0;let v=1;for(let j=1;j<=k;j++)v=v*(n-j+1)/j;return Math.round(v)};
const edges=(n)=>{let a=new Array(n).fill(0);for(let j=1;j<n;j++)for(let i=0;i<j;i++)if(rand(7)<2)a[j]|=1<<i;return a}
const enumWords=(pre,fn)=>{const n=pre.length,full=(1<<n)-1,word=[];let e=0;function go(mask){if(mask===full){e++;fn(word);return;}for(let j=0;j<n;j++)if(!(mask&(1<<j))&&(pre[j]&mask)===pre[j]){word.push(j);go(mask|(1<<j));word.pop();}}go(0);return e};
const key=(...a)=>a.join(','), inc=(map,k)=>map.set(k,(map.get(k)||0)+1);
let fixtures=0, counts=0, minors=0, strict=0, ambiguousOrder=0, windows=0;
for(let t=0;t<1800;t++){
 const q=3+rand(4),r=rand(3),s=rand(2),x=q,y=rand(q);let z=rand(q),w=rand(q);while(z===y)z=rand(q);while(w===y||w===z)w=rand(q);
 const pre=edges(q);let a=1,b=q+1;
 if(t%3===0){const p=rand(q+1),h=p+rand(q-p+1);a=p+1;b=h+1;for(let j=0;j<q;j++){if(j>=p)pre[j]|=(1<<p)-1;if(j>=h)pre[j]|=(1<<h)-1;}windows++;}
 const rp=edges(r),sp=edges(s),P=pre.slice();P.push((1<<(a-1))-1);
 for(let j=b-1;j<q;j++)P[j]|=1<<x;
 for(let j=0;j<r;j++){P.push(rp[j]<<(q+1));P[x]|=1<<(q+1+j);}
 for(let j=0;j<s;j++)P.push((sp[j]<<(q+1+r))|(1<<w));
 const er=enumWords(rp,()=>{}),es=enumWords(sp,()=>{});
 const C=new Map(),F=new Map();
 enumWords(pre,W=>{let i=W.indexOf(y)+1,l=W.indexOf(z)+1-i,m=W.indexOf(w)+1-i;if(l>0&&m>0&&(!s||m>l))inc(C,key(i,l,m))});
 enumWords(P,W=>{let i=W.indexOf(y),k=i-W.indexOf(x),l=W.indexOf(z)-i,m=W.indexOf(w)-i;if(k>0&&l>0&&m>0&&(!s||m>l))inc(F,key(k,l,m))});
 const A=new Map();
 for(const [str,c] of C){const [i,l,m]=str.split(',').map(Number);for(let k=1;k<=i;k++)if(a-1<=i-k&&i-k<=b-1){const val=er*es*bin(i-k+r,r)*c*bin(q-i-m+s,s);if(val)A.set(key(k,l,m),(A.get(key(k,l,m))||0)+val);}}
 for(const k of new Set([...A.keys(),...F.keys()])){counts++;if((A.get(k)||0)!==(F.get(k)||0))throw Error(JSON.stringify({q,r,s,x,y,z,w,a,b,pre,P,k,A:A.get(k),F:F.get(k)}))}
 const cols=[...new Set([...A.keys()].map(k=>k.split(',').slice(1).join(',')))].map(k=>k.split(',').map(Number));
 for(let k=1;k<q;k++)for(let kp=k+1;kp<=q;kp++)for(const [l,m] of cols)for(const [lp,mp] of cols){if(l>lp||m>mp||(l===lp&&m===mp))continue; const L=(F.get(key(kp,l,m))||0)*(F.get(key(k,lp,mp))||0),R=(F.get(key(k,l,m))||0)*(F.get(key(kp,lp,mp))||0);minors++;if((l<m)!==(lp<mp))ambiguousOrder++;if(L<R)throw Error(JSON.stringify({k,kp,l,m,lp,mp,L,R,pre,P}));strict+=L>R;}
 fixtures++;
}
console.log(JSON.stringify({fixtures,counts,minors,strict,ambiguousOrder,windows}));
