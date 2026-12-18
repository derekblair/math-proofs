const S=1000,F=1999,max=Math.max,min=Math.min;
function W(a,b,c,z){const X=max(a,b,c),Z=min(a,b,c),Y=a+b+c-X-Z,g=X*Y+Z*(X+Y);return X*Y>=Z*(X+Y)?X+Y<=z:g*g<=4*X*Y*Z*z;}
for(let i=185;i<607;i++){
 const a=i+1,U=min(750,a+180);
 if(!W(a,750,U,F-S+i)||!W(a,a,750,F-S+i)||!W(a,a,U,F-S+i))throw Error("pin-A global "+i);
}
if(!W(1000,820,750,1999)||!W(820,690,630,1629)||!W(820,690,1000,1999)||!W(820,450,360,1359)||!W(820,450,1000,1999)||!W(607,607,820,1999-S+607))throw Error("fixed bounds");
console.log("fixed rectangles PASS");
