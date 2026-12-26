"use strict";

/* Construct a rail-identity strip for a one-defect odd-jump alternating mask.
   No search or transfer-matching implementation is used. */
function identityWord(k, phase, d) {
  if (!Number.isSafeInteger(k) || k < 3 || !(k % 2)) throw Error("odd jump at least three required");
  if ((phase !== 0 && phase !== 1) || !Number.isInteger(d) || d < 0 || d > k) throw Error("invalid defect");
  const w = k + 1, L = 3 * w;
  const initial = Array.from({length:w}, (_,i) => Number((i%2===phase) !== (i===d)));
  const added = Boolean(initial[d]);
  const noSpoke = added ? (j => (j % w === d || j % w === (d+w-1)%w)) :
    d === 0 ? (j => j===1 || j===L-2) : (j => j===k-1+d || j===k+2+d);
  let a=initial[0], inner=initial.slice(1);const word=[];
  for(let j=0;j<L;j++){
    const s=Number(!noSpoke(j)), x=inner.shift(), b=2-a-s, y=2-x-s;
    if(b<0||b>1||y<0||y>1)throw Error("infeasible degree equation "+[k,phase,d,j]);
    word.push(b+2*y+4*s);a=b;inner.push(y);
  }
  if([a,...inner].some((n,i)=>n!==initial[i]))throw Error("different return mask");
  return {initial,word};
}

function verifyLiteral(k, phase, d) {
  const {initial,word}=identityWord(k,phase,d), w=k+1, L=word.length;
  const g=Array.from({length:2*L+2*w},()=>[]);
  const left=i=>2*L+i, right=i=>2*L+w+i;
  function edge(a,b){g[a].push(b);g[b].push(a);}
  if(initial[0])edge(left(0),0);
  for(let i=0;i<k;i++)if(initial[i+1])edge(left(i+1),2*i+1);
  for(let i=0;i<L;i++){
    const b=word[i];
    if(b&1)edge(2*i,i+1<L?2*i+2:right(0));
    if(b&2)edge(2*i+1,i+k<L?2*(i+k)+1:right(i+k-L+1));
    if(b&4)edge(2*i,2*i+1);
  }
  for(let i=0;i<2*L;i++)if(g[i].length!==2)throw Error("literal vertex degree");
  for(let i=0;i<w;i++)if(g[left(i)].length!==initial[i]||g[right(i)].length!==initial[i])throw Error("literal port degree");
  const seen=new Uint8Array(g.length);let rails=0,count=0;
  for(let i=0;i<w;i++)if(initial[i]){
    let from=-1,v=left(i);
    while(true){
      if(seen[v])throw Error("repeated vertex");
      seen[v]=1;if(v<2*L)count++;
      const next=g[v].find(x=>x!==from);
      if(next===undefined){if(v!==right(i))throw Error("nonidentity literal matching");break;}
      from=v;v=next;
    }
    rails++;
  }
  if(count!==2*L)throw Error("uncovered interior cycle");
  return {rails,interior:count};
}

function main(){
  let gadgets=0, rails=0, vertices=0;
  for(let k=3;k<=127;k+=2)for(let phase=0;phase<=1;phase++)for(let d=0;d<=k;d++){
    const data=verifyLiteral(k,phase,d);gadgets++;rails+=data.rails;vertices+=data.interior;
  }
  console.log({testedOddJumps:[3,127],gadgets,rails,vertices});
}
if(typeof module!=="undefined")module.exports={identityWord,verifyLiteral};
if(typeof require!=="undefined"&&require.main===module)main();
