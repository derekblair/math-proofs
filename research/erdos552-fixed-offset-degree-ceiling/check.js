"use strict";
function need(x,s){if(!x)throw Error(s);}
function geometry(q,ir){
 const even=!!ir, add=even?(a,b)=>a^b:(a,b)=>(a+b)%q;
 function times(a,b){
  if(!even)return (a*b)%q;
  let p=0;while(b){if(b&1)p^=a;b>>=1;a<<=1;if(a&q)a^=ir;}return p;
 }
 function dot(a,b){let v=0;for(let i=0;i<3;i++)v=add(v,times(a[i],b[i]));return v;}
 const P=[];for(let a=0;a<q;a++)for(let b=0;b<q;b++)P.push([1,a,b]);for(let b=0;b<q;b++)P.push([0,1,b]);P.push([0,0,1]);
 const v=P.length, abs=[], lines=P.map((p,i)=>{if(!dot(p,p))abs.push(i);return P.map((t,j)=>dot(t,p)?-1:j).filter(j=>j>=0);});
 for(const line of lines)need(line.length===q+1,"line size");
 const seen=new Set();for(const l of lines)for(let i=0;i<l.length;i++)for(let j=i+1;j<l.length;j++){const a=l[i]*v+l[j];need(!seen.has(a),"repeat pair");seen.add(a);}
 need(seen.size===v*(v-1)/2,"all pairs");need(abs.length===q+1,"absolute line/conic size");
 return {P,abs,lines,v};
}
function cert(adj,k,u){
 const N=adj.length, eps=k%2,tau=u+1+eps,z=adj.map(a=>k-a.length), delta=z.reduce((x,y)=>x+y,0), L=z.map((x,i)=>x>0?i:-1).filter(x=>x>=0);
 need(N===k*(k-1)-u,"N");
 const D=adj.map((a,i)=>adj.map((b,j)=>i!==j&&!a.some(t=>b.includes(t))?j:-1).filter(x=>x>=0));
 for(let i=0;i<N;i++) {
  const f=adj[i].reduce((a,j)=>a+z[j],0);
  need(D[i].length===(k-1)*z[i]+f-(u+1),"row");
  need(D[i].length>=adj[i].length%2,"parity");
  if(!z[i])need(f>=tau,"local typical weight");
 }
 if(z.every(x=>x===0||x===1)){
  const factor=k-1+tau-(eps===0?1:0);
  if(eps===0)need(factor*delta>=tau*N,"even-k low parity charge");
  else need((k-1+tau)*delta>=tau*N,"odd-k charge");
 }
 return {delta,min:Math.min(...adj.map(a=>a.length)),low:L.length};
}
function field(){
 let even=0,odd=0,totalRows=0,t1even=0,t1odd=0;
 for(const [q,ir] of [[4,7],[8,11],[16,19],[32,37],[5,0],[7,0],[11,0],[13,0],[17,0],[19,0]]){
  const {abs,lines,v}=geometry(q,ir),absS=new Set(abs),p=abs[0],L=lines.findIndex(l=>l.join()===abs.join());
  const maxU=Math.min(9,(q>>1)-1);
  for(let u=0;u<=maxU;u++){
   let F;
   if(ir){const Z=[];for(const y of lines[p])if(y!==p&&y!==L&&!Z.some(z=>lines[z].includes(y))&&Z.length<u)Z.push(y);
    need(Z.length===u&&Z.every(z=>!absS.has(z)),"independent tangent");F=new Set([p,...Z]);
   }else F=new Set(abs.slice(0,u+1));
   const R=lines.map((_,i)=>i).filter(i=>!F.has(i));
   const id=new Map(R.map((i,j)=>[i,j]));
   const adj=R.map(i=>lines[i].filter(j=>j!==i&&id.has(j)).map(j=>id.get(j)));
   const vR=cert(adj,q+1,u);need(vR.delta===(u+2)*q-u,"construction deficit");
   need(vR.min>=q-(ir?0:1),"min degree"); totalRows+=R.length;
   if(ir){even++;t1even++;}else {odd++;t1odd+=Number(vR.min>=q);}
  }
 }
 return {even,odd,totalRows,t1even,t1odd};
}
function arithmetic(){
 let controls=0;for(let T=1n;T<=100n;T++)for(let u=0n;u<=300n;u++)for(let eps=0n;eps<=1n;eps++){
  const tau=u+1n+eps,A=T*(2n*T+1n),floor=[(T+1n)**2n+1n,16n*A,4n*tau+4n,2n*u+2n].reduce((x,y)=>x>y?x:y);
  for(let k=floor+((floor&1n)===eps?0n:1n);k<=floor+4n;k+=2n){
   const N=k*(k-1n)-u;
   need(k*k-(T+1n)**2n>N-1n,"maximum degree");
   need(2n*N>=k*k,"far mean branch");
   need(k>=16n*A,"positive exceptions");
   need(k-1n+tau>=tau,"bracket bound");
   need(N>=(k-tau)*(k-1n+tau),"rounded linear bound");
   need(2n*(2n*k-3n-4n*tau)>=2n*k,"high energy worst h=1");
   controls++;
  }
 }return controls;
}
console.log(JSON.stringify({fields:field(),arithmetic:arithmetic()}));
