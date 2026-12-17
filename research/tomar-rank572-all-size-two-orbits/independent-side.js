"use strict";
const fs=require("node:fs");
const S=[3,5,6,9,10,12], E=Array.from({length:8},(_,i)=>Array.from({length:7-i},(_,j)=>[i,i+j+1])).flat();
const array4=[0,1,2,3], atom=(s,q)=>24+2*S.indexOf(s)+q, small=(p,k)=>8+4*p+k, deep=p=>36+p;
const labels=[...Array(8).fill(0),...array4.flatMap(p=>Array(4).fill(1<<p)),...S.flatMap(s=>[s,s]),...array4.map(p=>15^(1<<p))];
const inputs=name=>fs.readFileSync(name,"utf8").trim().split("\n").map(JSON.parse);
const seeds=inputs(process.argv[2]??"SEEDS.jsonl"),samples=inputs(process.argv[3]??"SAMPLE.jsonl");
function permutations(n){
 const recurse=(p,m)=>p.length===n?[p]:Array.from({length:n},(_,i)=>i).filter(i=>!(m>>i&1)).flatMap(i=>recurse([...p,i],m|1<<i));
 return recurse([],0);
}
function setup(s,x){
 const exterior=[];
 for(let p=0;p<4;p++)E.filter((e,i)=>s.complementMatchingMasks[p]>>i&1).forEach(([z,w],i)=>exterior.push([z,w,small(p,i),deep(p)]));
 for(const [j,l] of [3,5,9].entries())for(let k=0;k<4;k++){
  const [z,w]=E[s.rectangleCodes[j]>>(5*k)&31];
  exterior.push([z,w,atom(l,k>>1),atom(15^l,k&1)]);
 }
 for(const {kind,points:[a,b,c,d]} of x.lines)exterior.push(kind==="0112"?[a,atom(b>>1,b&1),8+c,8+d]:[8+a,8+b,8+c,8+d]);
 const shared=S.map(s=>[atom(s,0),atom(s,1),...array4.filter(i=>!(s>>i&1)).map(deep)]);
 const interior=array4.map(p=>{
  const Q=array4.filter(q=>q!==p), arms=Q.map(q=>[atom((1<<p)|(1<<q),0),atom((1<<p)|(1<<q),1)]);
  const X=array4.map(i=>small(p,i));
  const out=[];
  for(let z=0;z<2;z++)for(const pi of permutations(4)){
   const rows=pi.map((u,i)=>[X[u],arms[0][i>>1],arms[1][i&1],arms[2][(i>>1)^(i&1)^z]]);
   for(const [j,q] of Q.entries())for(const x of arms[j]){
    rows.push([x,deep(q),...X.filter(w=>!rows.slice(0,4).some(L=>L.includes(w)&&L.includes(x)))]);
   }
   out.push(rows);
  }
  return out;
 });
 return {labels,exterior,shared,interior};
}
function filterBlocks(lines, p, q, M){
 const codes=M.labels.map((v,i)=>v>>p&1?-1:i).filter(i=>i>=0);
 const index=new Map(codes.map((x,j)=>[x,j]));
 const groups=new Map();
 for(let i=0;i<40;i++)if((M.labels[i]>>p&1)&&!(M.labels[i]>>q&1))groups.set(i,[]);
 for(const L of lines){
  const contact=L.filter(x=>M.labels[x]>>p&1);
  if(contact.length===1&&groups.has(contact[0])){
   const mask=L.filter(x=>x!==contact[0]).reduce((s,x)=>s|(1<<index.get(x)),0);
   groups.get(contact[0]).push(mask);
  }
 }
 return [...groups.values()];
}
function hasOrthogonal(groups,firstOnly=false) {
 if(groups.length!==9||groups.some(g=>g.length!==9))throw Error("bad tangent groups");
 const rows=[],byBlock=Array.from({length:81},()=>[]),path=[];
 function visit(i,covered){
  if(i===9){
   if(firstOnly)return true;
   const k=rows.length;rows.push(path.slice());for(const n of path)byBlock[n].push(k);
   return false;
  }
  for(let j=0;j<9;j++)if(!(covered&groups[i][j])){
   path.push(9*i+j);if(visit(i+1,covered|groups[i][j]))return true;path.pop();
  }
  return false;
 }
 if(visit(0,0))return true;
 if(firstOnly||byBlock.some(r=>!r.length))return false;
 const used=new Uint8Array(81);
 function cover(i){
  if(i===9)return true;
  let min=null;
  for(let j=0;j<81;j++)if(!used[j]){
   const cand=byBlock[j].filter(r=>rows[r].every(x=>!used[x]));
   if(!cand.length)return false;
   if(!min||cand.length<min.length)min=cand;
   if(min.length===1)break;
  }
  for(const r of min){
   for(const q of rows[r])used[q]=1;
   if(cover(i+1))return true;
   for(const q of rows[r])used[q]=0;
  }
  return false;
 }
 return cover(0);
}
function pairTables(M) {
 const pairs=[];
 for(let p=0;p<4;p++)for(let q=p+1;q<4;q++){
  const [r,s]=[0,1,2,3].filter(x=>x!==p&&x!==q);
  const sharedExt=M.exterior.concat(M.shared), tests=[];
  let anyForward=0,anyBackward=0,both=0,noneFirst=0;
  for(const A of M.interior[r]){
   const row=[];
   for(const B of M.interior[s]){
    const lines=sharedExt.concat(A,B);
    const f=hasOrthogonal(filterBlocks(lines,p,q,M)),g=hasOrthogonal(filterBlocks(lines,q,p,M));
    anyForward+=Number(f);anyBackward+=Number(g);both+=Number(f&&g);
    row.push(Number(f&&g));
   }
   tests.push(row);
  }
  pairs.push({p,q,r,s,anyForward,anyBackward,both,tests});
 }
 return pairs;
}



const P=[0,1,2,3];
for(const [i,x] of samples.entries()){
 if(x.status!=='exterior')throw Error('unexpected nonexterior');
 const M=setup(seeds[x.i],x),ext=M.exterior.concat(M.shared);
 let reason=null;
 outer:for(const p of P)for(const q of P)if(p<q){
  const [r,s]=P.filter(z=>z!==p&&z!==q);let alive=false, tested=0;
  loop:for(const A of M.interior[r])for(const B of M.interior[s]){
   tested++;
   if(hasOrthogonal(filterBlocks(ext.concat(A,B),p,q,M))){alive=true;break loop;}
  }
  if(!alive){reason={pair:[p,q],tested};break outer;}
 }
 if(!reason){
  const T=pairTables(M),tmap=new Map(T.map(o=>[o.r+','+o.s,o]));
  let tuples=0;
  for(let a=0;a<48;a++)for(let b=0;b<48;b++)if(tmap.get('0,1').tests[a][b])
   for(let c=0;c<48;c++)if(tmap.get('0,2').tests[a][c]&&tmap.get('1,2').tests[b][c])
    for(let d=0;d<48;d++)if(tmap.get('0,3').tests[a][d]&&tmap.get('1,3').tests[b][d]&&tmap.get('2,3').tests[c][d])tuples++;
  reason={tuples};
 }
 console.log(JSON.stringify({i,...reason}));
}
