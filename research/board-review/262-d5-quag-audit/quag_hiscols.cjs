const fs=require('fs');const src=fs.readFileSync('/workspace/research/board-review/d5cert/grouped-enhanced-d5-check.cjs','utf8');
function grab(name){const i=src.indexOf('function '+name+'(');let d=0,j=src.indexOf('{',i);for(let k=j;k<src.length;k++){if(src[k]==='{')d++;else if(src[k]==='}'){d--;if(d===0)return src.slice(i,k+1);}}}
eval(src.split('\n')[1].replace(/^const /,'var ')+';'+['prefixData','tailTypes','signs','groupedTypes'].map(grab).join('\n')+';globalThis.H={prefixData,tailTypes,signs,groupedTypes};');
for(const l of fs.readFileSync(0,'utf8').trim().split('\n')){const a=l.trim().split(' ');const m=+a[1],w=a.slice(2,2+m).map(Number),kind=a[2+m];const P=H.prefixData(w,9);
 const cols=kind==='O'?H.tailTypes(P,5).map(t=>H.signs(P,t)):H.groupedTypes(P,5,{groupOrders:0,groupCols:0,groupSign:0});
 console.log(cols.length);for(const c of cols)console.log(c.v.join(' '));}
