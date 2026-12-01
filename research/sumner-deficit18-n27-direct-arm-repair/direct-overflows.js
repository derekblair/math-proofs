
"use strict";
const assert=require("node:assert/strict");
const modes=[];
const a=9,H=51;
const ov=[];
for(let b=1;b<16;b++)for(let i=1;b+i<=16;i++){
 const u=b<3?b:2*b-2;
 const d=u-b+Math.ceil(i/2);
 if(d>a)ov.push({b,i,d,t:16-b-i,U:u});
}
for(const w of ov){
 const loc=['p+','v-','v+'];
 for(let j=1;j<w.i;j++)loc.push("x"+j+"+","x"+j+"-");
 const options=[];
 for(const where of loc)for(let z=1;z<=w.t;z++)options.push({where,z});
 function rec(t,lo,arr){
  if(!t){
   let r=1,vIn=0,tIn=0,vOut=0,tOut=0,inside=0;
   for(const {where,z} of arr){
    const cap=z>=2?2*z-2:z;
    if(where==='p+')r+=cap;
    else if(where==='v-'){vIn+=cap;tIn+=z;}
    else if(where==='v+'){vOut+=cap;tOut+=z;}
    else inside+=z;
   }
   let ii=w.i;if(w.b===14&&ii===1&&vIn===1){ii=2;vIn=0;tIn=0;}
   let no=ii-1+inside;
   const o0=inside?(inside===1?Math.min(ii+1,2*no-2):no===6?8:2*no-2):ii-1;
   const C=w.U+ii+vIn+inside;
   modes.push({...w,ii,r,vIn,tIn,vOut,tOut,inside,o0,C,arr:[...arr]});return;
  }
  for(let j=lo;j<options.length;j++)if(options[j].z<=t){
   arr.push(options[j]);rec(t-options[j].z,j,arr);arr.pop();
  }
 }
 rec(w.t,0,[]);
}
function allocation(w,m,x,q,o,s){
 for(let u=0;u<=Math.min(a,q);u++)for(let z=0;z<=Math.min(w.r,x-q);z++)
  if(u+z+s<=x&&a-u<=m-1-o&&w.o0+w.r-z<=o&&w.C+a-u+w.r-z<=m)return true;
 return false;
}

assert.equal(ov.length,25);assert.equal(modes.length,545);
const deficit=(Q,m)=>Q*m-Q*(Q-1)/2;
function protect(Y,U,t,K) {assert(Y>=U&&K<=2*(Y-U+1-t),JSON.stringify({Y,U,t,K}));}
function nonpos(w,Q,m){
 if(Q===51&&m<=26){assert(m===25||6*11-15<=deficit(Q,m)&&7*11-21>deficit(Q,m));return 'regular-global';}
 if(w.tOut>0&&51-Q>=2*w.tOut){
  const S=Q-(w.vOut-1);
  if(S>=w.C+9+w.r&&S>17+Math.max(0,2*(w.o0+w.r)-1))return 'dense-tail';
 }
 if(w.vOut===1&&Q===50&&m===25){
  assert(w.tOut===1&&3*(25-14)-3>deficit(Q,m)&&Q-1-m-2>=15&&Q-Math.floor(deficit(Q,m)/2)-2>0);
  return 'greedy-one-sink';
 }
 if(w.vOut===2&&(Q===48||Q===49)&&m===24){
  assert(w.tOut===2);
  if(Q===48)assert(3*(24-13)-3>deficit(Q,m)&&Q-1-m-2>=14&&Q-Math.floor(deficit(Q,m)/2)-2>0);
  else assert(deficit(Q,m)===0&&Q>2);
  return 'greedy-two-tail';
 }
 if(w.b===14&&(w.vOut?m<=27:m<=28)){
  const s0=Q===50?0:w.vOut,D=14+a+s0,x=Q-1-m;
  assert(m>=D&&Math.floor(deficit(Q,m)/(m-D+1))+Math.max(0,2*w.o0-1)<m);
  const Y=m-w.ii;
  if(Y<26){
   const t=w.ii===2?4:3;assert(Q===50&&m===26||Q===51&&m===27);
   protect(Y,2*(14-t)-2,t,Math.floor(deficit(Q,m)/(m-15)));
   assert(Math.ceil(1.5*(14+t)-2)<=Y&&x>14+w.ii+s0);
  }
  assert(x-14-w.ii-s0>=w.r);
  return 'B14';
 }
 if(w.b===15&&m<=30){
  assert(Q===51&&m>=27);const x=50-m,D=deficit(Q,m);
  if(m===27)assert(Math.floor(D/(m-23))<m);
  if(m===28)assert(D-m*(m-23)<x);
  if(m===27||m===28){
   const Y=m-1,K=Math.floor(D/(m-14));
   assert(Math.ceil(1.5*(15+3)-2)<=Y);
   protect(Y,20,3,K);if(m===28)protect(Y,19,4,K);protect(Y,18,5,K);
  }
  if(m===29){
   assert(m*8-tri(x)===1&&tri(x)>m*7&&x*(x-1)/2>(x-1)*7+(x-1));
   const K=Math.floor(D/(m-14)),Y=m-1,E=Y-18;assert(K===13&&E===10);
   protect(Y,16,6,K);assert(E-Math.floor((K-2)/2)>=5&&E-Math.floor((K-1)/2)===4);
   assert(Y-K>=11&&Math.ceil(1.5*(15+5)-2)<=Y&&x-6>=a);
  }
  if(m===30)assert(m*7+1-tri(x)===1&&x*(x-1)/2>(x-1)*7+(x-1));
  return 'B15';
 }
 if(m>=w.C){
  const sIn=(w.vOut>0&&51-Q===2*w.vOut-1)?0:Math.min(w.vOut,Q-1-m);
  const D=a+w.b+w.tIn+sIn;
  if(m>=D&&Math.floor((Q*m-Q*(Q-1)/2)/(m-D+1))+Math.max(0,2*w.o0-1)<m&&Q-1-m-w.b-w.tIn-w.ii-w.inside-sIn>=w.r)return 'late';
 }
 return '';
}
const tri=v=>v*(v+1)/2;
function possible(w,m,x,s,k,cap,D,O,capO){
 for(let q=k;q<=cap;q++)for(let o=Math.max(O,q-1);o<=capO&&m-1-o+q>=D;o++)
  if(!allocation(w,m,x,q,o,s))return false;
 return true;
}
const fails={}, stats={};let total=0,minGap=Infinity;
const add=n=>stats[n]=(stats[n]||0)+1;
for(const w of modes)for(let Q=H-Math.max(0,2*w.vOut-1);Q<=H;Q++)for(let m=Math.ceil((Q-1)/2);m<Q;m++){
 total++;
 const x=Q-1-m,s=Math.min(x,w.vOut), C=w.C, minX=Math.max(1,C+a-m);
 const override=nonpos(w,Q,m);if(override){add(override);continue;}
 if(m===C){
  const cap=x-w.r, d=2*(m-cap-1)+1;
  const delta=tri(x)-m*(a-1)-Math.max(0,d)*(x-a+1);
  if(delta>0&&cap>=a&&possible(w,m,x,s,a,cap,a,w.o0,m-1)){add('boundary');continue;}
 }
 if(m>C){
  let found=false;
  if(m>=C+a){
   for(let I=a;I<=a+3&&!found;I++)for(let O=w.o0;O<=w.o0+w.r&&!found;O++){
    if(2*I-1+Math.max(0,2*O-1)>=m)continue;
    let ok=true;
    for(let q=0;q<=x&&ok;q++)for(let o=Math.max(O,q-1);o<m&&m-1-o>=I;o++)
     if(!allocation(w,m,x,q,o,s)){ok=false;break;}
    if(ok){add('strong-deg');found=true;}
   }
   if(found)continue;
  }
  const cmax=x-Math.max(0,w.r-(m-C));
  for(let k=minX;k<=a&&!found;k++)for(let cap=cmax;cap>=k&&cap>=cmax-3&&!found;cap--)for(let I=a;I<=a+3&&!found;I++)
   for(let O=w.o0;O<=w.o0+w.r&&!found;O++)for(let z=0;z<=3&&!found;z++){
    let bound=m*(k-1)+tri(I-k)+Math.max(0,2*O-1)*Math.max(0,O-k+1);
    if(cap<x)bound+=Math.max(0,2*(m-cap-1)+1)*(x-k+1);
    if(z)bound+=(2*z-1)*(x-k+1);
    if(bound>=tri(x))continue;
    if(!possible(w,m,x,s,k,cap,I,O,m-1-z))continue;
    found=true;add('cross');minGap=Math.min(minGap,tri(x)-bound);
   }
  if(found)continue;
 }
 let k=[w.b,w.i,w.o0,w.C,w.r,w.vOut,w.tOut,Q,m].join(',');
 (fails[k]??=[]).push(w.arr.map(x=>x.where+'='+x.z).join(' '));
}
assert.deepEqual(fails,{});assert.equal(total,22748);
console.log(JSON.stringify({overflow:ov.map(w=>[w.b,w.i,w.d,w.t]),modes:modes.length,total,stats,minGap}));
console.log('D18-N27-DIRECT-OVERFLOW-ARITHMETIC-PASS');
