"use strict";

// One label dispatch per transition of the parsed unary width program.
// Only local counts cross the JSON boundary. The absolute end position
// of this stage already exceeds the exact integer range of Number.
const {readFileSync} = require("node:fs");
const assert = require("node:assert/strict");
const {code, entry, m, rows, resume, drain, prefixOnly, cuts = []} = JSON.parse(readFileSync(0, "utf8"));
const square = m*m, cube = square*m;
assert(Number.isSafeInteger(8*cube) && 0 < rows && 2*rows <= square);
const height = new Float64Array(10);
let pc = entry, steps = 0;
const checkpoints = [];
assert(cuts.every((j, i) => prefixOnly && Number.isSafeInteger(j) &&
    (i ? cuts[i-1] : 0) < j && j < rows));
height[1] = m;

// Keep the registers of a transfer in locals until its next empty test.
// Only specialize a true-bit self-loop on distinct registers. Each
// dispatch tests the live source, updates each register by one and
// checks its word. No row length is used to infer a stack update.
function transfer(word) {
    const label = pc;
    const [src, dst, extra, yes] = code[label];
    assert(src >= 0 && dst >= 0 && src !== dst && src !== extra && dst !== extra);
    assert.equal(yes, label);
    let a = height[src], b = height[dst], c = extra === -1 ? 0 : height[extra];
    // The jump on each successful take is back to label. Keep that
    // PC implicit while it stays unchanged. Stop on the live height,
    // then check the number of transfers against the independent m.
    let issued = 0;
    while (a > 0) {
        --a;
        ++b;
        let actual = 39;
        if (extra !== -1) {
            ++c;
            actual = 5*actual + 4;
        }
        if (actual !== word) throw new Error(`word ${actual}, expected ${word}`);
        ++issued;
    }
    assert.equal(issued, m);
    steps += issued;
    height[src] = a;
    height[dst] = b;
    if (extra !== -1) height[extra] = c;
}

function expect(word, count = 1) {
    for (let i = 0; i < count; ++i) {
        const ins = code[pc];
        const src = ins[0];
        let actual = 1;
        if (src !== -1 && height[src] === 0) {
            actual = 5;
            pc = ins[4];
        } else {
            if (src !== -1) {
                --height[src];
                actual = 7;
            }
            if (ins[1] !== -1) {
                ++height[ins[1]];
                actual = 5*actual + 4;
            }
            if (ins[2] !== -1) {
                ++height[ins[2]];
                actual = 5*actual + 4;
            }
            pc = ins[3];
        }
        if (actual !== word) {
            throw new Error(`word ${actual}, expected ${word} at local step ${steps}`);
        }
        ++steps;
    }
}

function restore(n) {
    expect(5);
    expect(39, n);
    expect(5);
}

function copy() {
    if (prefixOnly) transfer(199);
    else expect(199, m);
    expect(5);
    if (prefixOnly) transfer(39);
    else expect(39, m);
    expect(5);
}

function product(isCube, first, end) {
    const test = pc;
    for (let j = first; ; ++j) {
        assert.equal(pc, test);
        const expected = isCube
            ? [0, m, 1, m, m, square-j, m*j, j, 0, 0]
            : [0, m, 1, m-j, m, m*j, 0, j, 0, 0];
        assert.deepEqual(Array.from(height), expected);
        if (isCube && j === cuts[checkpoints.length]) checkpoints.push(stop());
        if (j === end) return;
        expect(39);
        copy();
    }
}

function stop() {
    return [steps, pc, Array.from(height)];
}

function restart([label, registers]) {
    steps = 0;
    pc = label;
    height.set(registers);
}

expect(5, 2);
expect(9);
for (let j = 0; j < m; ++j) {
    expect(39);
    expect(199);
    expect(5);
    expect(39);
    expect(5);
}
restore(m);
copy();
product(false, 0, m);
restore(m);
const boundary = stop();
product(true, 0, rows);
const front = stop();
if (prefixOnly) {
    console.log(JSON.stringify([boundary, ...checkpoints, front]));
    return;
}

restart(resume);
assert.equal(pc, boundary[1]);
product(true, square-rows, square);
restore(square);
const back = stop();

restart(drain);
for (const n of [square, m, m, 1, m]) {
    expect(7, n);
    expect(5);
}
assert.equal(pc, -1);
console.log(JSON.stringify([boundary, front, back, stop()]));
