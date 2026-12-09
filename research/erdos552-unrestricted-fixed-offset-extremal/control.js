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
function restrict(q, G, u, even) {
 const {abs,lines}=G,p=abs[0],L=lines.findIndex(l=>l.join()===abs.join());
 let F;
 if(even){const Z=[];for(const y of lines[p])if(y!==p&&y!==L&&!Z.some(z=>lines[z].includes(y))&&Z.length<u)Z.push(y);
   need(Z.length===u&&Z.every(z=>!abs.includes(z)),"independent tangent");F=new Set([p,...Z]);
 }else F=new Set(abs.slice(0,u+1));
 const R=lines.map((_,i)=>i).filter(i=>!F.has(i)), id=new Map(R.map((i,j)=>[i,j]));
 return R.map(i=>new Set(lines[i].filter(j=>j!==i&&id.has(j)).map(j=>id.get(j))));
}
function makeHigh(adj,k){
 const G=adj.map(a=>new Set(a)), H=G.map((a,i)=>a.size===k?i:-1).filter(i=>i>=0);
 let x=-1,y=-1;
 for(const i of H){const j=H.find(j=>j!==i&&!G[i].has(j));if(j!==undefined){x=i;y=j;break;}}
 need(x>=0,"find high-producing nonedge");
 const doomed=[];
 for(const i of G[x])for(const j of G[y])if(G[i].has(j))doomed.push([i,j]);
 for(const [i,j] of doomed){G[i].delete(j);G[j].delete(i);}
 G[x].add(y);G[y].add(x);
 need(G[x].size===k+1&&G[y].size===k+1,"both highs survive");
 return {adj:G,removed:doomed.length};
}
function isolate(adj){
 const G=adj.map(a=>new Set(a));
 for(const j of G[0])G[j].delete(0);
 G[0].clear();return G;
}
function inspect(A,k,u){
 const N=A.length,s=k%2,tau=u+1+s,g=u+1,d=A.map(row=>row.size),z=d.map(d=>k-d);
 need(N===k*(k-1)-u,"roster");
 const common=new Uint8Array(N*N);
 for(const row of A){
  const a=[...row];
  for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++){
   const x=a[i]*N+a[j],y=a[j]*N+a[i];
   need(!common[x]&&!common[y],"C4 appeared");
   common[x]=common[y]=1;
  }
 }
 const r=Array.from({length:N},(_,i)=>{let r=0;for(let j=0;j<N;j++)if(i!==j&&!common[i*N+j])r++;return r;});
 const sum=a=>a.reduce((a,b)=>a+b,0),Az=A.map(row=>sum([...row].map(j=>z[j]))),D=sum(z),Z2=sum(z.map(x=>x*x)),R=sum(r);
 const P=sum(z.map(x=>Math.max(-x,0))),Q=sum(z.map(x=>Math.max(x,0)));
 need(Z2+R===(2*k-1)*D-g*N&&Q-P===D,"global defect identity");
 for(let i=0;i<N;i++){need(r[i]===(k-1)*z[i]+Az[i]-g,"literal pair-defect row");
   need(r[i]>=d[i]%2,"unmatched parity");}
 const hi=z.filter(x=>x<0).length, typ=z.filter(x=>x===0).length, lo=z.filter(x=>x>0).length;
 let U=0,V=0;
 for(let i=0;i<N;i++){
  if(z[i]<=0)U+=Az[i];
  const low=[...A[i]].filter(j=>z[j]>0).length;
  if(z[i]>0)V+=z[i]*(z[i]-1)+z[i]*low;
  if(z[i]<0)V+=-z[i]*(d[i]-low);
 }
 need(U===(k-1)*Q-V&&U>=tau*typ+g*hi+(k-1)*P,"nonlow exact loss/charge");
 let branch="outside";
 if(k>=8*tau+4){
  const L=Math.ceil(2*Math.sqrt(tau)),K=16*tau*(1+L),M=2*tau+2*K,B=tau*(u+2*M);
  need(D>=tau*k-B,"general envelope");
  branch=D>2*tau*k?"far":"near";
  if(branch==="near"){
   const sq=a=>a.reduce((s,x)=>s+x*x,0n),f=z.map(x=>BigInt(N*x-D)),af=d.map((di,i)=>BigInt(N*Az[i]-D*di)),A0=BigInt((1+L)*k);
   need(sq(af)<=A0*sq(f)&&Z2+R<=L*L*k*k,"Frobenius energy");
   for(let i=0;i<N;i++)if(z[i]<0)need(2n*af[i]>=BigInt(k*(-z[i])*N),"high energy sign");
   need(P<=K*k&&P+Q<=M*k,"high mass");
  }
 }
 return {N,k,u,D,min:Math.min(...d),max:Math.max(...d),hi,typ,lo,V,branch};
}
function arithmetic(){
 let n=0;
 for(let u=0n;u<10000n;u++)for(let eps=0n;eps<2n;eps++){
  const tau=u+1n+eps,k0=8n*tau+4n,k=k0+eps,N=k*(k-1n)-u;
  let L=0n;while(L*L<4n*tau)L++;
  const K=16n*tau*(1n+L),M=2n*tau+2n*K,B=tau*(u+2n*M);
  need(N*2n>=k*k&&k>=8n*tau+4n,"beta");
  need(2n*k-3n-8n*tau>=k,"high row");
  need(L*L>=4n*tau&&(L-1n)**2n<4n*tau,"root exact");
  need(tau*(N-M*k)>=(tau*k-B)*(k-1n),"final rounding");
  const P0=2n*(tau*u+tau*M)+16n*(2n*tau+K)**3n, kk=(tau+eps)*P0+2n, NN=kk*(kk-1n)-u;
  need(kk-1n+tau>(tau+eps)*P0,"exact integer denominator");
  need(NN-(kk-tau)*(kk-1n+tau)===tau*(tau-1n)-u&&tau*(tau-1n)>=u,"exact remainder");
  n++;
 }return n;
}
const even=geometry(32,37),odd=geometry(23,0);
const E0=restrict(32,even,0,true), E1=restrict(32,even,1,true), O=restrict(23,odd,1,false);
const p=makeHigh(E1,33), rows=[inspect(E0,33,0),inspect(E1,33,1),inspect(p.adj,33,1),inspect(isolate(E1),33,1),inspect(O,24,1)];
need(rows[2].hi>=2&&rows[2].branch==="near","positive high branch");
need(rows[3].min===0&&rows[3].branch==="near","no-minimum-degree branch");
need(rows[0].D===(0+2)*32&&rows[1].D===(1+2)*32-1&&rows[4].D===(1+2)*23-1,"sharp construction");
console.log(JSON.stringify({arithmetic:arithmetic(),rows,highSwitchMiddleEdges:p.removed}));
