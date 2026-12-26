const O=(v,m)=>{if(!v)throw Error(m)},M=(x,q)=>(x%q+q)%q,F=(x,h)=>Math.floor(x/2**h),bt=(x,i)=>(x>>>i)&1;
let s=1036201;function r(q){s^=s<<13;s^=s>>>17;s^=s<<5;return(s>>>0)%q;}
const D=(x,a)=>a.reduce((z,v,i)=>z+bt(x,i)*v,0),band=(z,m,q)=>M(z,q)===0||M(z,q)>=q-m;
let grades=0,shifts=0,uniform=0,aliases=0,range=0;
for(let m=1;m<=4;m++)for(let it=0;it<6;it++){
 let a=Array.from({length:m},()=>r(13)-6),c=r(13)-6,h=1+Math.floor(Math.log2(1+Math.abs(c)+a.reduce((q,v)=>q+Math.abs(v),0))),L=2**h,q=2**Math.ceil(Math.log2(8*m+1));
 for(let x=0;x<1<<m;x++){
  let z=c+D(x,a),support=M(z,2*m+2)===0;for(let j=0;j<=h;j++)support&&=band(F(c,j)+D(x,a.map(v=>F(v,j))),m,2*m+2);
  O(support===(z===0),"carry exact");grades++;
  let U=Array(q).fill(0),hits=0;
  for(let b=0;b<q*L;b++){
   let G=F(b*z,h),Q=F(b*c,h)+D(x,a.map(v=>F(b*v,h))),d=G-Q;O(d>=0&&d<=m,"floor carry");
   U[M(G,q)]++;if(band(Q,m,q))hits++;else O(z!==0,"no false negative");
   const Z=M(F(b*c,h),q)+D(x,a.map(v=>M(F(b*v,h),q)));O(Z>=0&&Z<=(m+1)*(q-1)&&M(Z,q)===M(Q,q),"small grade");range++;shifts++;
  }
  if(z){O(U.every(v=>v===L),"uniform high bits");O(hits<=(2*m+1)*L,"false bound");uniform++;}
 }
}
for(let m=1;m<=6;m++)for(let h=1;h<=6;h++)for(let q=1;q<=(m+1)*(2**h-1);q++){
 let x=q,a=Array.from({length:m+1},()=>{let b=Math.min(2**h-1,x);x-=b;return 16*b;});
 O(x===0,"digits");for(let j=0;j<=h+8;j++)if(j<=4||j>=4+h)O(M(a.reduce((s,v)=>s+F(v,j),0),q)===0,"alias outside gap");
 O(a.reduce((s,v)=>s+v,0)===16*q,"nonzero hidden");aliases++;
}
console.log({grades,shifts,uniform,aliases,range});