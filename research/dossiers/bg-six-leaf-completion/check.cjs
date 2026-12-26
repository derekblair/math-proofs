'use strict';
const leaves = 63, pop = n => {let s=0; for (;n;n&=n-1) s++; return s; };
const pairs = Array.from({length:63}, (_,i)=>i+1).filter(m=>pop(m)===2);
const masks = Array.from({length:63}, (_,i)=>i+1).filter(m=>pop(m)<=3 && Boolean((m&1) || (m&6)===6));
const pairCover = masks.map(m=>pairs.reduce((s,e,i)=>s|((m&e)===e?1<<i:0),0));
const rows = {};
const selected=[];
function search(i, cov) {
  if(cov===(1<<pairs.length)-1) {
    const d=pairs.filter(e=>selected.every(m=>Boolean(m&e)));
    if(d.length<2) throw new Error('missing forced pairs');
    const key=selected.length+':'+d.length;
    (rows[key]??=[]).push([...selected]);
  }
  if(selected.length===10) return;
  for(let j=i;j<masks.length;j++) {
    if(selected.some(m=>(m|masks[j])===leaves)) continue;
    selected.push(masks[j]); search(j+1,cov|pairCover[j]); selected.pop();
  }
}
search(0,0);
const keys=Object.keys(rows).sort();
if(keys.join(',')!=='10:2,10:5'||keys.some(k=>rows[k].length!==1))throw new Error(JSON.stringify(rows));
console.log(JSON.stringify({scope:'distinct mask supports with forced leaf-pairs 01 and 02; count controls, not proof',maskTypes:masks.length,maxCenters:10,rows},null,2));
