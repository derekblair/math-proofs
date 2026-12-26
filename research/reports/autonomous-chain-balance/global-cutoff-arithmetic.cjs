const assert=(x,m)=>{if(!x)throw Error(m)};
let checks=0;
function ok(x,m){assert(x,m);checks++}
ok(4n*40n*3n-11n*3n>11n*40n,'e inverse margin'); // (4/11-1/40)>1/3.
ok(60000000n*31n**2n*40n < 5n*10n**12n,'canopy loss');
ok(5760000n*(4n*40n**2n+1n) < (5n*10n**12n)**5n,'failure bound');
let factorial=1n,den=1n,numer=1n; // e^(7/3) partial Taylor up to term 6, common denominator 3^6*6!
for(let j=1n;j<=6n;j++)factorial*=j;
const Q=3n**6n*factorial;let N=0n,f=1n;
for(let j=0n;j<=6n;j++){if(j>0n)f*=j;N+=7n**j*(Q/(3n**j*f));}
ok(N>10n*Q,'ln10 < 7/3');
ok(13n*7n<31n*3n,'log cutoff');
const W=10n**15n;
ok(4n*10n**42n*2n**132n*(3n*W*W)**4n<10n**205n,'range multiplier');
ok(3n**1000n>10n**300n&&W*W>=1000n,'absorbed multiplier');
ok(64n*27n<2n**11n,'k bound');
console.log(JSON.stringify({checks}));