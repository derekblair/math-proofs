const span=n=>[...Array(n).keys()],ring=p=>p.map((v,i)=>[v,p[(i+1)%p.length]]),key=([u,v])=>Math.min(u,v)+","+Math.max(u,v);
const B=[[0,3,6,9],[8,5,2,15,12,14],[10,7,4,1],[17,11,16,13]], H=ring(span(18)), blue=B.flatMap(ring), G=H.concat(blue);
const S=new Set(G.map(key)), W=i=>i<=10, cut=E=>E.filter(([u,v])=>W(u)!==W(v)).map(key).sort().join("|");
const P=[0,1,2,3,4,5,6,9,8,7,10,11,12,13,14,15,16,17];
if(S.size!==36||new Set(P).size!==18||!ring(P).every(e=>S.has(key(e)))||cut(H)!=="0,17|10,11"||cut(blue)!=="2,15|8,14")throw Error("fixture");
if(span(18).some(u=>G.filter(e=>e.includes(u)).length!==4)||G.some(([u,v])=>W(u)&&W(v)&&u%2===v%2))throw Error("degree/bipartition");
let checked=0;
for(let x=0;x<18;x++)for(let y=x+1;y<18;y++){
 let V=new Set([span(18).find(i=>i!==x&&i!==y)]);
 for(let u of V)for(let e of G)if(e.includes(u)){let v=e.find(i=>i!==u);if(v!==x&&v!==y)V.add(v);}
 if(V.size!==16)throw Error("not 3-connected");checked++;
}
console.log({B,cutRed:cut(H),cutBlue:cut(blue),alternate:P,checked});