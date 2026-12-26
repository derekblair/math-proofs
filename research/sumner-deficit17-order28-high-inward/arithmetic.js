// Exact finite controls for order-28 deficit-17 incoming repairs.
const N0=53, d=11, U=Array.from({length:17},(_,n)=>n<2?n:2*n-2);
const bad=[]; let partitions=0;
for(let e=0;e<=15;e++){
 function grow(rem,k,A){
  if(rem===0){
   if(A.length>d)return;
   partitions++;
   let P=0;
   for(const b of A.slice().reverse()){
    P+=b;
    if(P+U[b]-b>d+e){bad.push([e,A]);break;}
   }
   return;
  }
  for(let j=k;j<=Math.min(14,rem);j++)grow(rem-j,j,[...A,j+1]);
 }
 grow(e,1,[]);
}
const need=(ok,desc)=>{if(!ok)throw Error(desc);};
need(partitions===669,"Marked partition count");
need(JSON.stringify(bad)===JSON.stringify([[12,[13]],[13,[14]],[14,[2,14]],[14,[15]],[15,[2,15]]]),"Centered queue exceptions");

const rows={};
for(const [b,a,required,tag] of [[13,4,23,"B13"],[14,3,24,"B14"],[14,2,25,"B14+B2"],
 [15,2,25,"B15"],[15,1,26,"B15+B2"]]){
 const list=[];
 for(let N=N0-2*a+1;N<=N0;N++)for(let m=Math.ceil((N-1)/2);m<U[b];m++){
  const K=Math.floor((N*m-N*(N-1)/2)/(m-b+2)), seats=m-K;
  need(m>=required && N-1-m>=b+a,"Greedy extension room");
  const deletions=Array.from({length:6},(_,i)=>i+1).find(k=>U[b-k]<=seats);
  need(deletions&&deletions<=5,"Repair number");
  if(b===15&&a===2){
   need(m>=26||deletions<=3,"Four-leaf repair");
   need(deletions<=4||(N===50&&m===27&&seats>=19),"Five-leaf repair");
  } else if(b===15)need(deletions<=3,"B15+B2 repair");
  else need(deletions<=(tag==="B14"?3:1),"Ordinary small deletion repair");
  list.push({N,m,K,seats,deletions});
 }
 rows[tag]=list;
}

const high=[];
for(const N of [52,53])for(let m=Math.ceil((N-1)/2);m<=30;m++){
 const K=Math.floor((N*m-N*(N-1)/2)/(m-14));
 const cases={};
 for(let ell=4;ell<=15;ell++){
  const simple=ell<=6?Math.floor(1.5*(16+ell)-2):Infinity;
  if(simple<=m){cases[ell]={direct:simple};continue;}
  const k=Math.min(ell-1,7), r=Math.max(0,Math.floor(K/2)+1-k);
  const safe=m-K+r;
  const cap=ell===4?22:ell===5?20:ell===6?19:U[16-k];
  need(m>=26&&safe>=cap&&N-1-m>=21,"Large branch repair");
  cases[ell]={k,r,safe,cap};
 }
 high.push({N,m,K,cases});
}
console.log(JSON.stringify({partitions,exceptions:bad,rows,high}));
