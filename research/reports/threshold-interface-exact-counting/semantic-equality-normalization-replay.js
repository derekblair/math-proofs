const o=(p,s)=>{if(!p)throw Error(s)},A=x=>x<0n?-x:x,B=BigInt,k=(x,i)=>(x>>>i)&1,n1=x=>x?1n:0n;
function E(x,g){return g.c+g.a.reduce((b,v,i)=>b+(k(x,i)?v:0n),0n);}
let sd=3991734;function r(n){sd^=sd<<13;sd^=sd>>>17;sd^=sd<<5;return(sd>>>0)%n;}
const box=g=>A(g.c)+g.a.reduce((s,v)=>s+A(v),0n), R=(n,L)=>({c:B(r(2*L+1)-L),a:Array.from({length:n},()=>B(r(2*L+1)-L))});
function comp(g){let H=1,m=g.a.length,U=[],D=box(g)+B(m)+2n;while((1n<<B(H))<=box(g))H++;
 for(let h=0;h<H;h++)for(let j=1;j<=m+1;j++)for(let p=-Math.floor(m/2);p<=0;p++){
  U.push({c:(g.c>>B(h))-B(j)+D*((g.c>>B(h+1))-B(p)),a:g.a.map(a=>(a>>B(h))+D*(a>>B(h+1))),h,j,p});}
 return U;}
let cases=0,points=0,tags=0,copyLTF=0,pairs=0,reverseChecks=0;
for(let n=1;n<=6;n++)for(let it=0;it<12;it++){
 let m=1+r(5), top=R(m,1000), gates=Array.from({length:m},()=>R(n,17)), U=comp(top), W=1<<Math.ceil(Math.log2(U.length));
 for(let x=0;x<(1<<n);x++){
  let y=gates.reduce((s,g,j)=>s|((E(x,g)>0n?1:0)<<j),0),count=0;
  for(let q=0;q<W;q++){
   const t=U[q];let F=1n;
   if(t){F=t.c;
     for(let j=0;j<m;j++){let g=gates[j],K=box(g)+1n;
       o(E(x,g)-K<=0n,"wrong tag suppresses");o((E(x,g)>0n)===(k(y,j)===1),"right copied threshold");
       if(E(x,g)>0n)F+=t.a[j];copyLTF++;}
     o(F===E(y,t),"raw packed score");}
   count+=Number(F===0n);tags++;
  }
  o(count===Number(E(y,top)>0n),"exact one tagged completion");points++;
 }
 cases++;
}
for(let n=1;n<=5;n++)for(let it=0;it<10;it++){
 let f=R(n,5),g=R(n,5),F=comp(f),G=comp(g),Y=Array.from({length:1<<n},(_,x)=>x);
 F=F.filter(t=>Y.some(x=>E(x,t)===0n));G=G.filter(t=>Y.some(x=>E(x,t)===0n));
 let D=1n+F.reduce((s,v)=>s+box(v),0n),U=[];
 for(let a of F)for(let b of G)U.push({c:a.c+D*b.c,a:a.a.map((z,i)=>z+D*b.a[i])});
 for(let x of Y){let p=U.reduce((s,u)=>s+n1(E(x,u)>=0n)-n1(E(x,u)>=1n),0n),a=n1(E(x,f)>0n),b=n1(E(x,g)>0n);
   o(p===a*b,"compiled product");let e=7n-13n*a+2n*b,q=49n-13n*a+32n*b-52n*p;
   o(q===e*e&&((-q)>=0n)===(e===0n),"square reversal");reverseChecks++;}
 pairs++;
}
console.log({cases,points,tags,copyLTF,pairs,reverseChecks});