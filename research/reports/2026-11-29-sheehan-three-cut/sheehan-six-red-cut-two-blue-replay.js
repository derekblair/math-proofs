function audit(k=3){
 const V=Array.from({length:2*k},(_,i)=>i),e=(x,y)=>2*k*Math.min(x,y)+Math.max(x,y);
 function all(A){if(!A.length)return [[]];return A.slice(1).flatMap(y=>all(A.filter(x=>x!==A[0]&&x!==y)).map(P=>[e(A[0],y),...P]));}
 const P=all(V).map(L=>L.map(q=>[q/(2*k)|0,q%(2*k)]));
 function conn(A,B){
  const G=V.map(()=>[]);for(const [x,y] of [...A,...B]){G[x].push(y);G[y].push(x);}let q=[0],seen=new Set(q);for(const x of q)for(const y of G[x])if(!seen.has(y)){q.push(y);seen.add(y);}return seen.size===2*k;
 }
 const C=P.map(A=>P.map(B=>conn(A,B))),p=0,q=P.findIndex(B=>conn(P[p],B));

 function masks(A,B){
 const may=P.flatMap((_,i)=>!C[i][B]?[i]:[]),out=[];
 for(let j=0;j<1<<may.length;j++){
 let Q=[A,...may.filter((_,i)=>j>>i&1)],ms=P.map((M,i)=>Q.reduce((s,o)=>s^+C[i][o],0));
 let mask=0n;for(let i=0;i<P.length;i++)if(ms[i])for(const [x,y] of P[i])mask|=1n<<BigInt(e(x,y));
 out.push({Q,mask,sz:mask.toString(2).split('1').length-1});}
 return out;
 }
 let X=masks(p,q),Y=masks(q,p),bad=[],min=99;
 for(const x of X)for(const y of Y){const z=x.mask&y.mask,c=z.toString(2).split("1").length-1;min=Math.min(min,c);if(!z)bad.push({x:x.Q,y:y.Q});}
 const ss={};for(const x of X)ss[x.sz]=(ss[x.sz]??0)+1; const masksX=[...new Set(X.map(x=>x.mask.toString()))]; return {ss,masksX,P,p,q,possible:X.length,minimumSupport:Math.min(...X.map(x=>x.sz)),min,nbad:bad.length,bad:bad.slice(0,5)};
}
const a=audit();
if(a.possible!==128||a.minimumSupport!==12||a.min!==9||a.nbad!==0||a.ss['12']!==128)throw Error('parity table mismatch');
"use strict";
function inspect(nx,ny,portsX,portsY,CX,CY,RX,RY){
 const n=nx+ny,e=(a,b)=>Math.min(a,b)*n+Math.max(a,b),mk=(P,start=0,cycle=false)=>P.slice(0,cycle?P.length:P.length-1).map((v,i)=>e(v+start,P[(i+1)%P.length]+start));
 const blue=[...mk(CX,0,true),...mk(CY,nx,true)],cross=portsX.map((v,i)=>e(v,portsY[i]+nx)),red=[...RX.flatMap(P=>mk(P)),...RY.flatMap(P=>mk(P,nx)),...cross];
 const all=new Set([...blue,...red]),A=Array.from({length:n},()=>[]);
 if(all.size!==2*n)throw Error('edge overlap');
 for(const x of all){const a=x/n|0,b=x%n;A[a].push(b);A[b].push(a);}
 if(!A.every(x=>x.length===4))throw Error('not simple quartic');
 let total=0,counts={},ref=false;
 function dfs(P,S){const v=P.at(-1);if(P.length===n){
  if(!A[v].includes(0)||P[1]>v)return;total++;
  const E=new Set(mk(P,0,true));
  if(red.every(x=>E.has(x)))ref=true;
  let U=cross.flatMap((d,i)=>E.has(d)?[i]:[]);
  counts[U.join('')]=(counts[U.join('')]??0)+1;return;
 }for(const w of A[v])if(!(S>>w&1))dfs([...P,w],S|1<<w);}
 dfs([0],1);
 if(!ref)throw Error('red is not Hamilton');
 return{n,total,allSix:counts['012345']??0,twoPairs:Object.keys(counts).filter(x=>x.length===2).length,twoCount:Object.entries(counts).filter(([x])=>x.length===2).reduce((z,[x,c])=>z+c,0),counts};
}
const outputs=[
 inspect(6,6,[0,1,2,3,4,5],[0,1,2,3,4,5],[0,2,4,1,3,5],[0,1,2,3,4,5],[[0,1],[2,3],[4,5]],[[0,2],[1,4],[3,5]]),
 inspect(3,3,[0,0,1,1,2,2],[0,1,0,2,1,2],[0,1,2],[0,1,2],[[0],[1],[2]],[[0],[1],[2]])
];
if(JSON.stringify(outputs.map(x=>[x.n,x.total,x.allSix,x.twoPairs,x.twoCount]))!=='[[12,164,10,9,72],[6,16,1,9,9]]')throw Error('literal fixture mismatch');
console.log(JSON.stringify({table:a,outputs},null,2));
