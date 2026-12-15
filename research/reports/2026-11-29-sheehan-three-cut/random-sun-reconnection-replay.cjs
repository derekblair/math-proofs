const assert = require("node:assert/strict");

function cycles(k, test) {
    const order = [0];
    const seen = new Set(order);
    function visit() {
        if (order.length === k) {
            test(order);
            return;
        }
        for (let v = 1; v < k; v++) {
            if (seen.has(v)) continue;
            seen.add(v);
            order.push(v);
            visit();
            order.pop();
            seen.delete(v);
        }
    }
    visit();
}

function oneOrbit(permutation) {
    let x = permutation[0];
    let length = 1;
    while (x !== 0) {
        x = permutation[x];
        length++;
    }
    return length === permutation.length;
}

function checkLiteral(order, expected) {
    const k = order.length;
    const n = 3 * k;
    const word = new Array(n);
    for (let j = 0; j < k; j++) {
        const i = order[j];
        const next = order[(j + 1) % k];
        word[3 * i] = j;
        word[3 * next + 1] = j;
        word[3 * i + 2] = j;
    }
    const root = Array.from({length: 2 * n}, (_, e) =>
        e < n ? [e, (e + 1) % n] : [e - n, n + word[e - n]]);
    const adjacency = Array.from({length: n + k}, () => []);
    for (let e = 0; e < 2 * n; e++) {
        const [a, b] = root[e];
        const used = e < n ? e % 3 !== 0 : a % 3 !== 2;
        if (used) {
            adjacency[a].push([b, e]);
            adjacency[b].push([a, e]);
        }
    }
    const core = [];
    let prev = -1;
    let current = 0;
    do {
        const [next, edge] = adjacency[current].find(([v]) => v !== prev);
        core.push(edge);
        prev = current;
        current = next;
    } while (current !== 0);
    assert.equal(core.length === n + k, expected);
    if (!expected) return;

    const chosen = new Set(core);
    const slot = new Map();
    for (let e = 0; e < 2 * n; e++) {
        if (chosen.has(e)) continue;
        const v = Math.min(...root[e]);
        assert(!slot.has(v));
        slot.set(v, e);
    }
    const lift = [];
    for (let i = 0; i < core.length; i++) {
        const a = core[i];
        const b = core[(i + 1) % core.length];
        const joint = root[a].find(v => root[b].includes(v));
        lift.push(a);
        if (slot.has(joint)) lift.push(slot.get(joint));
    }
    assert.equal(lift.length, 2 * n);
    assert.equal(new Set(lift).size, 2 * n);
    const edgeKey = (a, b) => Math.min(a, b) * 2 * n + Math.max(a, b);
    const original = Array.from({length: n}, (_, i) =>
        [edgeKey(i, n + i), edgeKey(i, n + (i + 1) % n)]).flat();
    const actual = new Set();
    for (let i = 0; i < lift.length; i++) {
        const a = lift[i];
        const b = lift[(i + 1) % lift.length];
        assert(root[a].some(v => root[b].includes(v)));
        actual.add(edgeKey(a, b));
    }
    assert.equal(original.filter(e => !actual.has(e)).length, 2 * k);
}

const counts = [];
for (let k = 1; k <= 10; k++) {
    let enumerated = 0;
    let joined = 0;
    cycles(k, order => {
        const product = new Array(k);
        for (let j = 0; j < k; j++) {
            product[order[j]] = (order[(j + 1) % k] + 1) % k;
        }
        const success = oneOrbit(product);
        enumerated++;
        if (success) joined++;
        if (k >= 3 && k <= 7) checkLiteral(order, success);
    });
    assert.equal(joined * (k + 1), k % 2 ? 2 * enumerated : 0);
    counts.push({k, enumerated, joined});
}

const moments = [];
for (const m of [3, 4]) {
    const n = 3 * m;
    const c = new Array(m).fill(0);
    const word = new Array(n);
    const templates = [];
    for (let a = 0; a < n; a++) {
        for (let b = a + 2; b < n; b++) {
            for (let d = b + 2; d < n; d++) {
                if (a !== 0 || d !== n - 1) templates.push([a, b, d]);
            }
        }
    }
    let cases = 0;
    let total = 0;
    let second = 0;
    function partitions(i, labels) {
        if (i === n) {
            cases++;
            let count = 0;
            for (const [a, b, d] of templates) {
                if (word[a] === word[(b + 1) % n] &&
                    word[b] === word[(d + 1) % n] &&
                    word[d] === word[(a + 1) % n] &&
                    new Set([word[a], word[b], word[d]]).size === 3) count++;
            }
            total += count;
            second += count * (count - 1);
            return;
        }
        for (let v = 0; v <= Math.min(labels, m - 1); v++) {
            if (c[v] === 3) continue;
            c[v]++;
            word[i] = v;
            partitions(i + 1, labels + Number(v === labels));
            c[v]--;
        }
    }
    partitions(0, 0);
    function falling(a, p) {
        let product = 1;
        for (let i = 0; i < p; i++) product *= a - i;
        return product;
    }
    assert.equal(total * falling(n, 6), cases * templates.length * falling(m, 3) * 216);
    moments.push({n, cases, templates: templates.length, total, second});
}
console.log({counts, moments});


function auditOverlap(n,k){
    const all=[];
    function cutSet(a,start){
        if(a.length===k){
            if(a[0]===0&&a.at(-1)===n-1)return;
            cycles(k,order=>{
                const pi=Array(k);
                for(let i=0;i<k;i++)pi[order[i]]=order[(i+1)%k];
                if(!oneOrbit(pi.map(j=>(j+1)%k)))return;
                all.push({a:[...a],pairs:a.map((v,i)=>[v,(a[pi[i]]+1)%n])});
            });
            return;
        }
        for(let i=start;i<n;i++)cutSet(a.concat(i),i+2);
    }
    cutSet([],0);
    let over=0,disjoint=0,compatibleOver=0,min=Infinity;
    for(let i=0;i<all.length;i++)for(let j=i+1;j<all.length;j++){
        const a=all[i], b=all[j];
        const union=new Set(a.a.concat(b.a));
        const r=union.size;
        let s=0; for(const v of union) if(!union.has((v+n-1)%n))s++;
        const overlap=r!==2*k||s<r;
        if(!overlap){disjoint++;continue;}
        over++;
        const dad=Array.from({length:n},(_,i)=>i), used=new Set();
        function root(i){while(dad[i]!==i)i=dad[i];return i;}
        for(const [u,v] of a.pairs.concat(b.pairs)){used.add(u);used.add(v);dad[root(u)]=root(v);}
        const sizes=new Map();
        for(const u of used){const x=root(u);sizes.set(x,(sizes.get(x)??0)+1);}
        assert.equal(used.size,r+s);
        const t=used.size-sizes.size;
        assert(t>=s+1);
        min=Math.min(min,t-s);
        if([...sizes.values()].every(z=>z<=3))compatibleOver++;
    }
    return {n,k,templates:all.length,over,disjoint,compatibleOver,min};
}
console.log({overlapAudit:[auditOverlap(15,3),auditOverlap(14,5)]});
