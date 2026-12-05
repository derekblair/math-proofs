
const I=Array.from({length:9},(_,i)=>i);
const sig=I.map(i=>[0,Math.floor(i/3),i%3]);
const min3=(d,j)=>Math.min(d[j],d[j+1],d[j+2]),max3=(d,j)=>Math.max(d[j],d[j+1],d[j+2]);
function submasks(m,k){
 const o=[];for(let v=m;;v=(v-1)&m){if(pop(v)===k)o.push(v);if(!v)break}return o;
}
function pop(n){let z=0;for(;n;n&=n-1)z++;return z;}
function extSet(sel,P,t){
 const s=2*pop(P)-sel.length, base=Math.floor(s/3),d=Array(9).fill(-base), out=new Map(),off=[];
 function rec(j){
  if(j===sel.length){
   if(min3(d,0)!==0||max3(d,0)!==t)return;
   const lo2=min3(d,3),hi2=max3(d,3),lo3=min3(d,6),hi3=max3(d,6);
   if(hi2-lo2>3||hi3-lo3>5)return;
   const key=[lo2,hi2,lo3,hi3].join();
   if(!out.has(key))out.set(key,[[lo2,hi2,lo3,hi3],off.slice()]);
   return;
  }
  const i=sel[j], delta=(P>>i&1)?1:-1;
  for(let p=0;p<(j===0?1:3);p++){
   const ix=sig[i].map((v,r)=>3*r+(p+3-v)%3);off[j]=p;
   for(const x of ix)d[x]+=delta;
   rec(j+1);
   for(const x of ix)d[x]-=delta;
  }
 }
 rec(0);
 const cand=[...out.values()];
 return cand.filter(([[a,b,c,d]],i)=>!cand.some(([[w,x,y,z]],j)=>i!==j&&w>=a&&x<=b&&y>=c&&z<=d));
}
const profiles=new Map();
function leftSet(unsel,mode){
 let key=unsel.join()+':'+mode;
 if(profiles.has(key))return profiles.get(key);
 const all=[];
 for(let k=0;k<3**unsel.length;k++){
  const res=unsel.map((_,j)=>Math.floor(k/3**j)%3), n=res.reduce((s,v)=>s+v,0);
  if(n%3!==(1-mode+3)%3)continue;
  const h=Math.floor(n/3), d=Array(9).fill(0), out=new Map(), off=[];
  function rec(j){
   if(j===unsel.length){
    if(min3(d,0)<h||max3(d,0)>h+1-mode)return;
    const vec=[min3(d,3)-h,max3(d,3)-h,min3(d,6)-h,max3(d,6)-h],key=vec.join();
    if(!out.has(key))out.set(key,[vec,off.slice()]);return;
   }
   const i=unsel[j], n=res[j];
   for(let p=0;p<(n===0?1:3);p++){
    const ix=sig[i].flatMap((v,r)=>Array.from({length:n},(_,k)=>3*r+(p+k+3-v)%3));off[j]=p;
    for(const x of ix)d[x]++;
    if(max3(d,0)<=h+1-mode)rec(j+1);
    for(const x of ix)d[x]--;
   }
  }
  rec(0);all.push([res,[...out.values()]]);
 }
 profiles.set(key,all);
 return all;
}
function cover(X,Y){
 return X.some(([[l2,h2,l3,h3]])=>Y.some(([[a,b,c,d]])=>l2+a>=-1&&h2+b<=2&&l3+c>=-2&&h3+d<=3));
}
function scan(){
 let stats=new Map(), examples=[];
 for(let m=0;m<512;m++){
  const k=pop(m);if(k<5)continue;
  const sel=I.filter(i=>m>>i&1),left=I.filter(i=>!(m>>i&1));
  for(let p=m;;p=(p-1)&m){
   let a=pop(p), t=((2*a-k)%3+3)%3;
   if(t!==2){
    let X=extSet(sel,p,t),L=leftSet(left,t),K=[k,a].join(',');
    if(L.length){
     let st=stats.get(K)??[0,0,0,0,0];
     st[0]++;st[1]+=L.length;
     let bad=0;
     for(const [r,Y] of L)if(!cover(X,Y)){bad++;if(examples.length<20)examples.push({sel,p,a,t,r,X,Y});}
     st[2]+=bad;st[3]+=bad>0;st[4]+=!X.length;
     stats.set(K,st);
    }
   }
   if(!p)break;
  }
 }
 return {stats:[...stats].sort(),examples};
}

const ans=scan(), tally={};
for(const [k,[s,n,b,f,e]] of ans.stats){
 if(b||f||e)throw Error('prefix failure '+k);
 const j=k.split(',')[0];tally[j]??=[0,0];tally[j][0]+=s;tally[j][1]+=n;
}
if(JSON.stringify(tally)!==JSON.stringify({5:[2646,71442],6:[3612,32508],7:[3060,9180],8:[1539,1539],9:[171,171]}))throw Error('roster');
for(const [k,row] of ans.stats)console.log(k,row.join(' '));
console.log('TOTAL',11028,114840,0);
