// Harness: extract Cleveland's prefixData/tailTypes/signs/groupedTypes from his checker text (unmodified) and dump per-node rosters.
const fs=require('fs');const src=fs.readFileSync('/workspace/research/board-review/d5cert/grouped-enhanced-d5-check.cjs','utf8');
function grab(name){const i=src.indexOf('function '+name+'(');let d=0,j=src.indexOf('{',i);for(let k=j;k<src.length;k++){if(src[k]==='{')d++;else if(src[k]==='}'){d--;if(d===0)return src.slice(i,k+1);}}}
const line2=src.split('\n')[1];
eval(line2.replace(/^const /,'var ')+';'+['prefixData','tailTypes','signs','groupedTypes'].map(grab).join('\n')+';globalThis.H={prefixData,tailTypes,signs,groupedTypes};');
const lines=fs.readFileSync(0,'utf8').trim().split('\n');
for(const l of lines){const a=l.split(' ').map(Number);const m=a[1],w=a.slice(2,2+m);const P=H.prefixData(w,9);
 const T=H.tailTypes(P,5).map(t=>t.o.join(',')+'|'+t.r.length);const st={groupOrders:0,groupCols:0,groupSign:0};
 let g=[];try{g=H.groupedTypes(P,5,st);}catch(e){g=null;}
 console.log(T.join(';')+(T.length?';':'')+'\t'+st.groupOrders+' '+(g?g.length:-1));}
