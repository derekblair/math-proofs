const cert=[];
for(let m=0;m<64;m++){
 const G=Array.from({length:6},(_,i)=>i).filter(i=>m&(1<<i));
 if(G.length!==4)continue;
 let T=null;for(let i=0;i<6;i++)for(let d of [3,4]){
  const J=[i,(i+1)%6,(i+d)%6];if(J.every(j=>G.includes(j)))T=J;
 }
 if(!T)throw G;cert.push({good:G,chosen:T});
}
if(cert.length!==15)throw Error("wrong mask count"); console.log(JSON.stringify({tested:cert.length,cert}));
