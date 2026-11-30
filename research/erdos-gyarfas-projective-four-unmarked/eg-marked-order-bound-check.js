"use strict";
const targets=[4,8,16];

function lifts(length,unmarked){
 if(unmarked<0||unmarked>length)throw Error("bad boundary count");
 return targets.some(k=>2*length-unmarked<=k&&k<=3*length-2*unmarked);
}

function check(){
 const allowed={};
 for(let d=3;d<=8;d++){
  allowed[d]=Array.from({length:d},(_,i)=>i+1).filter(u=>!lifts(d,u));
 }
 const expected={3:[1,3],4:[3],5:[1,4,5],6:[2,3,6],7:[3,4,5,7],8:[5,6,7]};
 if(JSON.stringify(allowed)!==JSON.stringify(expected))throw Error("single face");

 // The second face meets the unique unmarked vertex on a facial triangle.
 const triangleNeighbors={};
 for(let d=4;d<=8;d++)triangleNeighbors[d]=allowed[d].filter(u=>!lifts(d+1,u));
 if(JSON.stringify(triangleNeighbors)!==JSON.stringify({4:[],5:[],6:[3],7:[5,7],8:[6,7]}))
   throw Error("triangle neighbors");
 const cornerCases=[];
 for(const [d,us] of [[6,[3]],[7,[5,7]],[8,[6,7]]])
  for(const u of us)for(const overlap of (u===d?[2]:[1,2])){
    const length=3+6+d-6;
    const unmarked=3+u-overlap-1;
    if(!lifts(length,unmarked))throw Error("triangle and hexagon triple");
    cornerCases.push({d,u,overlap,length,unmarked});
  }

 const otherCases=[[8,1],[6,4],[6,5],[8,3],[8,4]];
 if(otherCases.some(([d,u])=>!lifts(d,u)))throw Error("nontriangle corner exclusions");

 // Exact charges in units 1/1260, divisible by 3u for all relevant u.
 const rate=(d,u)=>420*(45-5*d)/u;
 for(let d=4;d<=8;d++)for(const u of allowed[d])if(!Number.isInteger(rate(d,u)))
  throw Error("nonintegral units");
 const maxOutsideWithSquare=rate(5,1)+rate(4,3)+rate(5,4);
 const maxOutsideWithoutSquare=rate(5,1)+2*rate(6,2);
 const maxTriangleWithoutHex=rate(3,1)+2*rate(7,5);
 const maxTriangleWithHex=rate(3,1)+rate(6,3);
 const maxima={maxOutsideWithSquare,maxOutsideWithoutSquare,maxTriangleWithoutHex,maxTriangleWithHex};
 for(const value of Object.values(maxima))if(value>14700)throw Error("charge cap");
 if(14700*6/1260-2!==68)throw Error("original order coefficient");
 return {allowed,triangleNeighbors,cornerCases:cornerCases.length,otherCases:otherCases.length,maxima,chargeScale:1260,originalOrderCoefficient:68};
}

console.log(JSON.stringify(check(),null,2));

