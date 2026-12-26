"use strict";
function replay(){
 let seed=75802111;
 const rand=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>9)%n;
 const sgn=x=>x===0n?0:x<0n?-1:1;
 const signPair=(u,v,a)=>{const x=sgn(u),y=sgn(v);return !x?y:!y||x===y?x:x*sgn(u*u-a*v*v);};
 const stat={fixtures:0,affineSigns:0,exactTies:0,largeCloseSigns:0,determinantIdentities:0,cramerEquations:0,rankFactors:0};
 const ar=(n,f)=>Array.from({length:n},(_,i)=>f(i));
 const zero=[0n,0n,0n,0n],one=[1n,0n,0n,0n];
 const add=(u,v)=>ar(4,i=>u[i]+v[i]), neg=u=>u.map(a=>-a);
 const sub=(u,v)=>add(u,neg(v)), equal=(u,v)=>u.every((x,i)=>x===v[i]);
 function calc(a,b){
  const multiply=(u,v)=>{const o=zero.slice();for(let i=0;i<4;i++)for(let j=0;j<4;j++)o[i^j]+=u[i]*v[j]*(i&j&1?a:1n)*(i&j&2?b:1n);return o;};
  const sign=u=>{const p=signPair(u[0],u[1],a),q=signPair(u[2],u[3],a);
    if(!p)return q;if(!q||p===q)return p;
    const v=sub(multiply([u[0],u[1],0n,0n],[u[0],u[1],0n,0n]),multiply([b,0n,0n,0n],multiply([u[2],u[3],0n,0n],[u[2],u[3],0n,0n])));
    return p*signPair(v[0],v[1],a);
  };
  const det=M=>M.length===0?one:M[0].reduce((total,x,j)=>{
    const term=multiply(x,det(M.slice(1).map(row=>row.filter((_,k)=>k!==j))));
    return add(total,j%2?neg(term):term);
  },zero);
  return {multiply,sign,det};
 }
 for(let f=0;f<90;f++){
   const a=[2n,3n,5n][f%3],b=f%5===0?a:[7n,11n,13n][f%3];
   const {multiply,sign,det}=calc(a,b);
   const vv=()=>BigInt(rand(17)-8),field=()=>[vv(),vv(),vv(),vv()];
   const left=()=>[vv(),vv(),0n,0n],right=()=>[vv(),0n,vv(),0n];
   const dot=(u,v)=>u.reduce((t,x,i)=>add(t,multiply(x,v[i])),zero);
   const dim=2+f%3;
   for(let trial=0;trial<35;trial++){
     const x=ar(dim,left),y=ar(dim,left),p=ar(dim,right),q=ar(dim,right);
     if(trial%7===0&&a===b){p[0]=x[0];q[0]=y[0];}
     const A=left(),B=left(),L=right(),R=right();
     const score1=add(add(A,B),dot(x,y)),score2=add(add(L,R),dot(p,q));
     const assembled=add(add(sub(A,L),sub(B,R)),dot([...x,...p],[...y,...q.map(neg)]));
     if(sign(assembled)!==sign(sub(score1,score2)))throw Error("score difference");
     stat.affineSigns++;
   }
   const M=ar(dim,()=>ar(dim,field)), solution=ar(dim,field), rhs=M.map(row=>dot(row,solution));
   const denominator=det(M);
   if(sign(denominator)){
     for(let j=0;j<dim;j++){
      const numerator=det(M.map((r,i)=>r.map((p,k)=>k===j?rhs[i]:p)));
      if(!equal(numerator,multiply(denominator,solution[j])))throw Error("Cramer solve");
      stat.cramerEquations++;
     }
   }
   const singular=M.map((r,i)=>i===dim-1?M[0].slice():r);
   if(!equal(det(singular),zero))throw Error("singular");
   stat.determinantIdentities++;
   if(b===a){if(sign([0n,1n,-1n,0n])!==0||sign([-a,0n,0n,1n])!==0)throw Error("correlated root tie");stat.exactTies+=2;}
   const X=ar(4,()=>ar(2,left)),Y=ar(2,()=>ar(4,left));
   const product=X.map(row=>ar(4,j=>dot(row,Y.map(r=>r[j]))));
   for(let row=0;row<2;row++)for(let col=0;col<2;col++){
    const rs=[row,row+1,3],is=[col,col+1,3];
    if(sign(det(rs.map(i=>is.map(j=>product[i][j])))))throw Error("rank factor");
    stat.rankFactors++;
   }
   stat.fixtures++;
 }
 let x=1n,y=0n;
 for(let i=0;i<220;i++){
   [x,y]=[x+2n*y,x+y];
   const {sign}=calc(2n,3n),correct=sgn(x*x-2n*y*y);
   if(sign([x,-y,0n,0n])!==correct)throw Error("Pell sign");
   if(sign([0n,0n,x,-y])!==correct)throw Error("bivariate Pell shift");
   stat.largeCloseSigns+=2;
 }
 return stat;
}
function normReplay(){
 const sgn=x=>x===0n?0:x<0n?-1:1, abs=x=>x<0n?-x:x;
 function sqrtFloor(n){let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const b=(a+n/a)>>1n;if(b>=a)return a;a=b;}}
 function nested([c0,c1,c2,c3],a,b){
   const q=(x,y)=>!x?sgn(y):!y||sgn(x)===sgn(y)?sgn(x):sgn(x)*sgn(x*x-a*y*y);
   const f=q(c0,c1),g=q(c2,c3);
   return !f?g:!g||f===g?f:f*q(c0*c0+a*c1*c1-b*(c2*c2+a*c3*c3),2n*(c0*c1-b*c2*c3));
 }
 function byNorm(c,a,b){
   const M=c.reduce((m,x)=>abs(x)>m?abs(x):m,1n);
   const T=BigInt((4n*M*(a+1n)*(b+1n)).toString(2).length);
   const q=1n<<(4n*T+10n);
   const x=sqrtFloor(a*q*q),y=sqrtFloor(b*q*q);
   const value=c[0]*q*q+c[1]*x*q+c[2]*y*q+c[3]*x*y;
   return (abs(value)<<(3n*T+1n))<q*q?0:sgn(value);
 }
 const out={normSigns:0,normTies:0,normCloseSigns:0};
 const check=(q,a,b,close=false)=>{const v=nested(q,a,b);if(byNorm(q,a,b)!==v)throw Error("norm sign");out.normSigns++;out.normTies+=+(v===0);out.normCloseSigns+=+close;};
 let seed=501262;
 const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>9)%n;
 for(let t=0;t<1000;t++){
   const a=[2n,3n,5n][t%3],b=t%4?a:[7n,11n,13n][t%3];
   check(Array.from({length:4},()=>BigInt(rnd(101)-50)),a,b);
   if(a===b){check([0n,1n,-1n,0n],a,b);check([-a,0n,0n,1n],a,b);}
 }
 let x=1n,y=0n;
 for(let i=0;i<220;i++){[x,y]=[x+2n*y,x+y];check([x,-y,0n,0n],2n,3n,true);check([0n,0n,x,-y],2n,3n,true);}
 return out;
}
console.log(JSON.stringify({...replay(),...normReplay()}));
