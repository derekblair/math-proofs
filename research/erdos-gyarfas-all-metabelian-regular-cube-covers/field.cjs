'use strict';
function field(p,f){
 const mod=x=>(x%p+p)%p,N=f===1?p:p*p;
 if(f===1)return {p,N,add:(a,b)=>mod(a+b),neg:a=>mod(-a),prod:(a,b)=>mod(a*b)};
 if(p!==3)throw Error('F9 only');
 return {p,N,add:(a,b)=>mod(a%3+b%3)+3*mod(Math.floor(a/3)+Math.floor(b/3)),neg:a=>mod(-(a%3))+3*mod(-Math.floor(a/3)),prod:(a,b)=>{const [x,y,z,w]=[a%3,Math.floor(a/3),b%3,Math.floor(b/3)];return mod(x*z-y*w)+3*mod(x*w+y*z)}};
}
const range=n=>Array.from({length:n},(_,i)=>i);
function aff(q,r,F) {
 const K=[1];for(let i=1;i<q;i++)K.push(F.prod(K[i-1],r));
 if(K.some((v,j)=>K.indexOf(v)!==j)||F.prod(K.at(-1),r)!==1)throw Error('not primitive');
 const dec=a=>Math.floor(a/q),ang=a=>a%q;
 const mul=(a,b)=>q*F.add(dec(a),F.prod(K[ang(a)],dec(b)))+(ang(a)+ang(b))%q;
 const inv=a=>{const i=(q-ang(a))%q;return q*F.neg(F.prod(K[i],dec(a)))+i;};
 return {K,mul,inv,R:range(F.N*q),dec,ang};
}
function build(M,E,R,mul){
 const A=Array.from({length:M*R.length},()=>[]);
 for(const [a,b,k] of E)for(const h of R){const i=M*h+a,j=M*mul(h,k)+b;A[i].push(j);A[j].push(i);}
 return A;
}

module.exports={field,aff,range,build};
