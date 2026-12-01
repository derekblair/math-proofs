# Compressed exact low-order box cover

This is a replacement replay for the **same low-order inward domain** in [the full sharp proof](DERIVATIVE-SHARP-FULL.md), not a new mathematical scope. Instead of beginning with every coarse grid cell, start with one rectangle per order. A rectangle can be accepted without splitting if its directed enclosure passes. Otherwise try each available dyadic grid cut at the middle boundary index, compare the two resulting bound sums, and recurse on the smaller one. If a single original grid cell fails, use the same exact adaptive dyadic midpoint method as before.

The choice between cuts cannot invalidate coverage: both are closed overlapping splits, and all leaves pass the original exact check. The grid-index heuristic has no authority to accept a leaf. Preparing score enclosures once per order and endpoint also avoids recomputing the statistics for each box. The generic validity of binary closed covers and directed rounding has been [checked in Lean](SharpKLBoxCover.lean); the application of those lemmas to this example and the numerical replay are not Lean-verified yet.

Reproduced all orders 2–1023 in 1,030,960 accepted leaves, down from 8,760,674 (about 8.50× fewer). This is a leaf count comparison, not a Lean runtime or speedup claim.

| n range | Leaves |
|---|---:|
| 2–128 | 35119 |
| 129–256 | 71043 |
| 257–384 | 98185 |
| 385–512 | 121797 |
| 513–640 | 145348 |
| 641–768 | 169721 |
| 769–896 | 188586 |
| 897–1023 | 201161 |
| Total | 1030960 |

```javascript
const run = (() => {
const T=1n<<48n,S=1<<18,SB=BigInt(S),AD=1<<17,H=AD*S,G=H/1024,B=1024n;
const fl=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b),ce=(a,b)=>-fl(-a,b);
function srt(x){if(x<=1n)return x;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let z=(y+x/y)/2n;if(z>=y)return y;y=z;}}
function l12(P,Q){
 if(P<Q||P>2n*Q)throw 'log range';let a=P-Q,c=P+Q,an=a,cn=c,s=0n;
 for(let i=0n;i<16n;i++){s+=2n*T*an/((2n*i+1n)*cn);an*=a*a;cn*=c*c;}
 if(18n*T*an>=264n*cn)throw 'log tail';
 return [s,s+17n];
}
const L2=l12(2n,1n);
function log(P,Q){let j=0n;while(P>2n*Q){Q*=2n;j++;}const [a,b]=l12(P,Q);return [a+j*L2[0],b+j*L2[1]];}
const p=[];for(let j=-60n;j< -8n;j+=2n)p.push([1n,1n<<(-j)]);
for(let j=-8n;j< -1n;j++)for(let i=0n;i<8n;i++)p.push([8n+i,8n*(1n<<(-j))]);
p.push([1n,2n]);
const logs=p.map(([P,D])=>[log(D,P),log(D,D-P)]);
const a=[];for(let j=-14;j<0;j++)for(let k=0;k<8;k++)a.push((8+k)*2**(j+14));a.push(AD);
const root=a.map(v=>Number(srt(4n*SB*SB*BigInt(v)/BigInt(AD))+1n));
const E=ce(T*(2n*B*B-2n*B+1n),2n*B*B),ft=[];let e=T;
for(let j=0n;j<=32n*B;j++){ft.push(Number(ce(j*e*SB,B*T)));e=ce(e*E,T);}
const peak=Number(ce(1000n*SB,2718n)),flat=ft[32768];
const powers=Array.from({length:1024},(_,i)=> {const k=BigInt(i);return k**k;});
function prepare(n){
 const N=BigInt(n),mass=[S],entropy=[[0n,0n]];let c=1n;
 for(let k=1n;k<=N;k++){const j=N-k;c=c*(j+1n)/k;
  mass.push(Number(ce(c*powers[Number(k)]*powers[Number(j)]*SB,powers[n])));
  const [a,b]=log(N,k), [u,v]=j===0n?[0n,0n]:log(N,j);
  entropy.push([-k*b-j*v,-k*a-j*u]);
 }return [mass,entropy];
}
function scores(n,H,j,pair,lp){
 const N=BigInt(n),[P,D]=pair??p[j],[[a,b],[u,v]]=lp??logs[j],K=Number(ce(N*P,D));
 const lo=new Float64Array(n+1),hi=new Float64Array(n+1);
 for(let k=K;k<=n;k++){
   const i=BigInt(k),l=N-i,[L,U]=H[k];
   const x=fl((L+i*a+l*u)*SB,T),y=ce((U+i*b+l*v)*SB,T);
   lo[k]=Number(x<0n?0n:x);hi[k]=Number(y);
 }
 return [K,lo,hi];
}
const roots=new Map(a.map((x,i)=>[x,root[i]]));
function rt(w){let s=roots.get(w);if(s!==undefined)return s;s=Number(srt(4n*SB*SB*BigInt(w)/BigInt(AD))+1n);roots.set(w,s);return s;}
function run(first,last){let boxes=0,max=0,arg=[],splits=0,base=0,deep=0;
for(let n=first;n<=last;n++){
 const [mass,E]=prepare(n),A=a.findIndex(u=>u*16*n>=AD)-1;
 let prev=scores(n,E,0), splitCache=new Map();
 function mid(l,r){
   const d=l[1]>r[1]?l[1]:r[1];let m=l[0]*(d/l[1])+r[0]*(d/r[1]),D=2n*d;
   while((m&1n)===0n){m/=2n;D/=2n;}
   const id=m.toString()+'/'+D.toString();
   let b=splitCache.get(id);
   if(b===undefined){b=[m,D,scores(n,E,0,[m,D],[log(D,m),log(D,D-m)])];splitCache.set(id,b);}
   return b;
 }
 function bound(LR,HR,v,w) {
   const [K,_,hi]=LR[2],[K2,low]=HR[2];let sum=0;
   for(let k=K;k<=n;k++){
     const L=k<K2?0:v*low[k],U=w*hi[k];let f;
     if(L>=32*H){sum+=(n-k+1)*flat;break;}
     if(L>=H)f=ft[Math.floor(L/G)];
     else if(U<=H)f=ft[Math.ceil(U/G)];
     else f=peak;
     sum+=Math.ceil(f*mass[k]/S);
   }
   return Math.ceil(rt(w)*sum/S);
 }
 function check(LR,HR,v,w,j,i,depth){
   const tot=bound(LR,HR,v,w);
   if(1000*tot<735*S){
     if(tot>max){max=tot;arg=[n,j,i,depth];}boxes++;if(depth>deep)deep=depth;return;
   }
   if(depth>=24)throw Error('unclosed '+[n,j,i,tot/S]);
   splits++;
   const m=(v+w)>>1;
   if(depth%3!==2||m===v){const z=mid(LR,HR);check(LR,z,v,w,j,i,depth+1);check(z,HR,v,w,j,i,depth+1);}
   else{check(LR,HR,v,m,j,i,depth+1);check(LR,HR,m,w,j,i,depth+1);}
 }

 const rows=p.map((x,j)=>[...x,scores(n,E,j)]);
 function wide(j,k,i,l,d){
    const B=bound(rows[j],rows[k],a[i],a[l]);
    if(1000*B<735*S){if(B>max){max=B;arg=[n,j,i,d];}if(d>deep)deep=d;boxes++;return;}
    if(k===j+1&&l===i+1){check(rows[j],rows[k],a[i],a[l],j,i,0);return;}
    let m=(j+k)>>1,t=(i+l)>>1;
    const vp=k===j+1?Infinity:bound(rows[j],rows[m],a[i],a[l])+bound(rows[m],rows[k],a[i],a[l]);
    const va=l===i+1?Infinity:bound(rows[j],rows[k],a[i],a[t])+bound(rows[j],rows[k],a[t],a[l]);
    splits++;
    if(vp<va){wide(j,m,i,l,d+1);wide(m,k,i,l,d+1);}
    else{wide(j,k,i,t,d+1);wide(j,k,t,l,d+1);}
 }
 base++;wide(0,p.length-1,Math.max(0,A),a.length-1,0);
}
if(base+splits!==boxes)throw Error("bad cover count");
return {first,last,base,boxes,splits,deep,max:max/S,arg};}
return run;
})();
for(const [first,last] of [[2,128],[129,256],[257,384],[385,512],[513,640],[641,768],[769,896],[897,1023]]) console.log(run(first,last));
```
