const F=(b,l)=>{
 if(b<=2)return b;
 if(l<=3 &&b>=5)return b+1;
 let c=2*b-2;
 if(b>=16)c=31;
 c=Math.min(c,b+l-1+Math.floor((b+l-2)/2));
 if(b===13&&l<=4)c=Math.min(c,22);
 if(b===12&&l<=5)c=Math.min(c,20);
 if(b===11&&l<=6)c=Math.min(c,19);
 return c;
};

function prove(B,O,Qmin){
 const Dneed=26-O,mMax=(B===16?30:2*B-3), fail=[];
 let profile=0;
 for(let Q=Qmin;Q<=51;Q++)for(let m=Math.ceil((Q-1)/2);m<=mMax;m++)for(let l=2;l<=B-1;l++){
   if(m>=Dneed&&F(B,l)<=m)continue;
   const D=Q*m-Q*(Q-1)/2;
   for(let K=0;K<=D/(m-B+2);K++){
      let caps=[];
      for(let z=0;z<=m;z++){
         const a=m-z;let best=-1;
         if(a>=Dneed)for(let k=1;k<=l-1;k++){
             if(Q-1-a-k<O)continue;
             let c=F(B-k,l);
             const E=a-c;
             if(E>=0){best=Math.max(best,E,2*(E+1-k));if(B===16&&l===4&&k===3)best=Math.max(best,Math.min(E+2,2*(E-1)));}
         }
         caps[z]=(best<0||a<Dneed)?K:K-best-1;
      }
      const Rmax=D-(m-B+2)*K;
      const z0=caps.findIndex(x=>x>=0);
      if(z0<0)continue;
      let p=0,q=1;
      for(let z=z0+1;z<=m;z++)if(caps[z]>=0&&(caps[z]-caps[z0])*q>p*(z-z0)){
        p=caps[z]-caps[z0];q=z-z0;
      }
      for(let R=0;R<=Rmax;R++){
         const arcs=m*K-D+R-K*(K-1)/2;
         if(arcs<0||arcs>K*(Q-K))continue;
         profile++;
         if(R>=z0*(Q-K)&&q*arcs<=q*caps[z0]*(Q-K)+p*(R-z0*(Q-K)))fail.push({B,O,Q,m,l,K,R,arcs,p,q,z0});
      }
   }
 }
 return{B,O,Qmin,profile,fail};
}
for(const [B,O,Q] of [[13,4,44],[14,3,46],[15,2,48],[16,1,50]]){
 const r=prove(B,O,Q);
 console.log(JSON.stringify(r));
 if(r.fail.length)process.exitCode=1;
}

function assert(ok,msg){if(!ok)throw Error(msg);}
const overload=[];let partitions=0;
for(let e=0;e<=15;e++){
 function visit(rem,min,jobs){
  if(!rem){
   if(jobs.length>10)return;
   partitions++; let P=0,W=10+e;
   const J=jobs.slice().reverse();
   for(const b of J){W=Math.max(W,P+(b===16?31:2*b-2));P+=b;}
   if(W>10+e)overload.push([e,J]);
   return;
  }
  for(let s=min;s<=rem;s++)visit(rem-s,s,[...jobs,s+1]);
 }
 visit(e,1,[]);
}
const expected=[[11,[12]],[12,[13]],[13,[13,2]],[13,[14]],[14,[14,2]],[14,[15]],[15,[14,2,2]],[15,[15,2]],[15,[14,3]],[15,[16]]];
assert(partitions===658&&JSON.stringify(overload)===JSON.stringify(expected),"left queue roster");
for(let Q of [42,43]){
 const m=21,D=m*Q-Q*(Q-1)/2;
 assert(m-Math.floor(D/11)>=20&&Q-1-m-1>=6,"B12 small high-set case");
}
for(let Q of [50,51])for(let m=25;m<=27;m++){
 const D=m*Q-Q*(Q-1)/2;
 assert(m-Math.floor(D/(m-14))>=14&&Q-1-m-3>=1,"B16 four-leaf drop cap14");
}
console.log(JSON.stringify({partitions,overload}));
if(!process.exitCode)console.log("SUMNER-DEFICIT17-ORDER27-ALL-POSITIVE-INDEPENDENT-CHECK-PASS");
