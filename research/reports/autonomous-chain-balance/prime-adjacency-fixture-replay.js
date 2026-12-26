/* Literal prime-poset and contraction checks. */
const mos=[96,52,32,16,0,0,0],n=mos.length,all=(1<<n)-1,less=(x,y)=>!!(mos[x]>>y&1);
let ext=[],p=[];
function take(U){if(!U){ext.push(p.slice());return}for(let i=0;i<n;i++)if(U>>i&1){
 let ok=true;for(let j=0;j<n;j++)if((U>>j&1)&&less(j,i))ok=false;
 if(ok){p.push(i);take(U^(1<<i));p.pop();}
}}take(all);
if(ext.length!==169)throw Error("extensions");
const num=(x,y)=>ext.reduce((s,z)=>s+(z.indexOf(x)<z.indexOf(y)),0);
const L=[1,0,3,2,6,4,5],minor=[],blockers=[];
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(2*num(L[i],L[j])<=ext.length)throw Error("majority");
let modules=0;for(let M=1;M<all;M++)if(M&(M-1)){
 let module=true;
 for(let x=0;x<n;x++)if(!(M>>x&1)){
  const signs=Array.from({length:n},(_,y)=>y).filter(y=>M>>y&1).map(y=>less(x,y)?1:less(y,x)?-1:0);
  if(!signs.every(s=>s===signs[0]))module=false;
 }if(module)modules++;
}if(modules)throw Error("not prime");
const span=Array.from({length:n},(_,i)=>i);
for(let i=0;i+1<n;i++){
 const x=L[i],y=L[i+1],D=span.filter(t=>less(t,y)&&!less(t,x)),U=span.filter(t=>less(x,t)&&!less(y,t));
 blockers.push([D.filter(t=>!D.some(d=>less(t,d))).length,U.filter(t=>!U.some(s=>less(s,t))).length]);
 minor.push(num(y,x));
}
if(JSON.stringify(blockers)!=="[[0,2],[0,2],[1,1],[1,1],[2,0],[2,0]]"||String(minor)!=="69,73,53,53,73,69")throw Error("fixture");
function shuffles(k,r){
 const out=[];
 function go(a,b,x){if(!a&&!b){out.push(x);return}if(a)go(a-1,b,x+'C');if(b)go(a,b-1,x+'O');}
 go(k,r,"");return out;
}
const ar=shuffles(1,3),br=shuffles(2,3),event=(x,i)=>[...x].reduce((c,a,j)=>c+(a==='C'&&j<x.indexOf('O',x.indexOf('O')+1)),0)>=i;
const vals=[ar.filter(x=>event(x,1)).length,br.filter(x=>event(x,1)).length,br.filter(x=>event(x,2)).length];
if(String(vals)!=="2,7,3")throw Error("rank split");
console.log(JSON.stringify({extensions:ext.length,minor,blockers,nontrivialAutonomousSets:modules,rankSplit:vals}));