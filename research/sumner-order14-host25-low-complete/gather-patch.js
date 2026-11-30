"use strict";
const fs=require("node:fs");
const s=fs.readFileSync(process.argv[2],"utf8"),key="if(misses.length<160)misses.push(m);";
if(s.split(key).length!==2)throw Error("unexpected base source");
process.stdout.write(s.replace(key,"misses.push([m.key,m.cls]);"));