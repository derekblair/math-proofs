const fs=require('fs')
const P=JSON.parse(fs.readFileSync(process.argv[2]||'PRIOR.log','utf8'))
const q=k=>BigInt(P[k])
if(q('cap28')!==545626220n||q('all')!==5536584069n||q('open')!==q('cap28')+q('zeroOut')+q('lowerResidual'))throw Error('unexpected pinned census')
const remaining=q('zeroOut')+q('lowerResidual')
const a={separateHighInwardRecovered:q('cap28'),leftoverRawUpperBound:remaining,stableTotal:q('all'),stableCertifiedLowerBound:q('all')-remaining,order30Total:q('all')-3n,order30CertifiedLowerBound:q('all')-3n-remaining,order29CertifiedLowerBoundUnchanged:q('order29')}
if(a.stableCertifiedLowerBound!==q('stable')+q('cap28')||a.order30CertifiedLowerBound!==q('order30')+q('cap28'))throw Error('raw disjoint count or finite correction')
console.log(JSON.stringify(a,(_,x)=>typeof x==='bigint'?String(x):x))
