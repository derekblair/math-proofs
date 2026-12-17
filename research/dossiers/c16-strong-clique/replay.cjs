const fs = require('node:fs');
const base = ['weighted-gen.js', 'weighted-fast.js', 'weighted-contacts16.js'];
for (const name of ['weighted-check16-42.js', 'weighted-check16-43.js']) {
  const source = [...base, name].map(f => fs.readFileSync(require('node:path').join(__dirname, f), 'utf8')).join('\n');
  const rows = new Function(source)();
  if (rows.length !== 15 || rows.at(-1).q !== 14 || rows.at(-1).graphs !== 2) throw Error('Unexpected rows');
  if (name.includes('-42')) for (const [field, count] of [['vectors', 59957], ['checks', 6384], ['calls', 113880]]) {
    if (rows.reduce((n, row) => n + row[field], 0) !== count) throw Error(field);
  }
  console.log(name, JSON.stringify(rows));
}
