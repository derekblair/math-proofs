'use strict';
console.log((() => {
const ck=(b,m)=>{if(!b)throw Error(m)};
let seed=0x238faaa7;const rnd=m=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%m};
function transform(A){
 const P=A.slice();for(let s=1;s<A.length;s*=2)for(let a=0;a<A.length;a+=s*2)for(let c=0;c<s;c++){
  const u=P[a+c],v=P[a+s+c];P[a+c]=u+v;P[a+s+c]=u-v;
 }return P;
}
let cases=0,nodes=0,products=0,convolutions=0,syndromeCounts=0,tied=0;
for(let r=1;r<=5;r++)for(let d=1;d<=4;d++)for(let f=0;f<8;f++){
 const m=1<<r,M=4+r+f,L=Array.from({length:1<<M%7},()=>({a:Array.from({length:d},()=>rnd(11)-5),z:rnd(m)})),
 R=Array.from({length:1<<((M+1)%7)},()=>({a:Array.from({length:d},()=>rnd(11)-5),z:rnd(m)}));
 const T=Array.from({length:d},()=>rnd(11)-8);
 const tree=(S,j)=>{
  const A=S.slice().sort((l,r)=>l.a[j]-r.a[j]),o={min:A[0].a[j],max:A.at(-1).a[j],j};
  if(A.length>1){const a=A.length>>1;o.l=tree(A.slice(0,a),j);o.r=tree(A.slice(a),j);}
  if(j+1<d)o.inner=tree(A,j+1);else{o.R=A;o.L=[];}
  return o;
 };
 const bottom=tree(R,0),blocks=new Set();
 function query(node,X) {
  if(!node||node.max<T[node.j]-X.a[node.j])return;
  if(node.min>=T[node.j]-X.a[node.j]){
   if(node.inner)query(node.inner,X);else{node.L.push(X);blocks.add(node);}return;
  }
  query(node.l,X);query(node.r,X);
 }
 for(const a of L)query(bottom,a);
 const out=Array(m).fill(0),truth=Array(m).fill(0);
 for(const a of L)for(const b of R)if(a.a.every((v,i)=>v+b.a[i]>=T[i])){
  truth[a.z^b.z]++;if(a.a.some((v,i)=>v+b.a[i]===T[i]))tied++;
 }
 for(const C of blocks){
  if(C.L.length*C.R.length<r*m){
   products++;for(const u of C.L)for(const v of C.R)out[u.z^v.z]++;
  }else{
   convolutions++;const U=Array(m).fill(0),V=U.slice();
   for(const u of C.L)U[u.z]++;for(const v of C.R)V[v.z]++;
   const F=transform(U),G=transform(V),Y=transform(F.map((v,i)=>v*G[i]));
   Y.forEach((v,i)=>{ck(v%m===0,'integral');out[i]+=v/m;});
  }
  nodes++;
 }
 ck(out.every((v,i)=>v===truth[i]),'syndrome join');
 syndromeCounts+=m;cases++;
}
return {cases,nodes,products,convolutions,syndromeCounts,tied};
})());
