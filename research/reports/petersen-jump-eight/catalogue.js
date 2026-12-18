// Generates exactly the realizable local signatures for a block whose length is the jump.
// Matching indices use the existing transfer format, with right ports before left ports.
function generateShortCatalogue(k){
 if(!Number.isInteger(k)||k<1||k>29) throw RangeError("supported generator jump is 1..29");
 const r=k+1, out=[];
 for(const first of [0,1]){
  function walk(i,outer,left,right,word,mate,loose){
   if(i===k){
    if(outer){
     if(loose===null)throw Error("unmatched opening");
     mate[0]=loose;mate[loose]=0;
    }
    out.push({left,right:right|outer,word,M:mate.slice()});
    if(outer){mate[0]=-1;mate[loose]=-1;}
    return;
   }
   const a=r+i+1,b=i+1;
   if(outer){
    mate[a]=b;mate[b]=a;
    walk(i+1,1,left|(1<<(i+1)),right|(1<<(i+1)),word+"3",mate,loose);
    mate[a]=mate[b]=-1;
   }
   for(const incoming of [0,1]){
     const port=incoming?a:b;
     if(outer){
      mate[loose]=port;mate[port]=loose;
      walk(i+1,0,left|(incoming<<(i+1)),right|((1-incoming)<<(i+1)),word+(4+2*(1-incoming)),mate,null);
      mate[loose]=mate[port]=-1;
     } else {
      walk(i+1,1,left|(incoming<<(i+1)),right|((1-incoming)<<(i+1)),word+(5+2*(1-incoming)),mate,port);
     }
   }
  }
  walk(0,first,first,0,"",Array(2*r).fill(-1),first?r:null);
 }
 return out;
}

module.exports = {generateShortCatalogue};
