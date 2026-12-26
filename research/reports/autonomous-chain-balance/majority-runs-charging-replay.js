/* Exact literal audit of the six majority-run charging obstruction. */
const F=[116,104,96,64,0,64,0],n=7,E=[];
const less=(a,b)=>!!(F[a]>>b&1), ok=x=>F.every((m,a)=>F.every((_,b)=>!(m>>b&1)||x.indexOf(a)<x.indexOf(b)));
function permutations(R,p){if(!R.length){if(ok(p))E.push(p);return;}for(const x of R)permutations(R.filter(y=>y!==x),[...p,x]);}
permutations([...Array(n).keys()],[]);
const pc=(p,a,b)=>p.indexOf(a)<p.indexOf(b);
const vec=p=>Array.from({length:5},(_,i)=>!pc(p,i,i+1)?-1:ok(p.map(x=>x===i?i+1:x===i+1?i:x))?0:1);
const M=Array.from({length:5},(_,i)=>E.filter(p=>vec(p)[i]<0).length),Q=Array.from({length:5},(_,i)=>E.filter(p=>vec(p)[i]>0).length);
if(E.length!==49||String(M)!=="19,12,15,22,21"||String(Q)!=="15,25,23,12,16")throw Error("counts");
let max=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const k=E.filter(p=>pc(p,j,i)).length;if(2*k>=E.length)throw Error("majority order");max=Math.max(k,max);}
if(max!==22||[0,1,2,3,4].some(i=>[0,1,2,3,4].some(j=>i!==j&&E.every(p=>vec(p)[i]!==1||vec(p)[j]===-1))))throw Error("bounds");
const examples=["1025364","0215364","0412536","0412536","1304256"].map(x=>x.split("").map(Number));
const cert=examples.map(p=>{if(!E.some(q=>String(p)===String(q)))throw Error("not extension");return vec(p);});
const D=[0,0,0,0,0];for(const v of cert)v.forEach((u,i)=>D[i]+=u);
if(String(D)!=="1,1,3,1,1")throw Error("charging");
console.log(JSON.stringify({extensions:E.length,M,Q,max,positiveCertificate:D}));