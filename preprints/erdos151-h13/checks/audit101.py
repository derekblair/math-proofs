#!/usr/bin/env python3
"""Axiom audit of freshly built Erdos151 modules.

Writes Audit.lean into the scratch directory. It imports the given root
modules, prints the axioms of the named declarations and checks every
constant of every listed module against propext, Classical.choice and
Quot.sound with Lean's transitive collectAxioms. The audit runs the pinned
lean with the lane's fixed flags. Exit status is zero only when the audit
file itself elaborates, prints the AUDITED line and reports no error.

  LEAN_PATH=... python3 -IB audit101.py --scratch "$S" --name Audit101 \\
      --roots RamseyGuard100 RamseyMap100 --named Guard100.copy \\
      --list modules.txt
"""
import argparse
import os
import subprocess
import sys
import time
from pathlib import Path

MOD = 'MathProofs.Erdos151.'
ARGS = ['--trust=0', '-j1', '-t0', '-M', '24576', '-DwarningAsError=true', '-DElab.async=false']

TEMPLATE = """import Lean.Util.CollectAxioms
{imports}{open}
{named}
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let modules := #[
{names}]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut total := 0
  for m in modules do
    let some i := env.getModuleIdx? m | throwError "missing module {{m}}"
    let ns := env.header.moduleData[i]!.constNames
    if ns.isEmpty && !((m.toString.splitOn "Join").length > 1) then throwError "empty module {{m}}"
    total := total + ns.size
    let mut all := #[]
    for n in ns do
      for ax in ← collectAxioms n do
        unless allowed.contains ax do throwError "unexpected axiom {{ax}} in {{n}}"
        unless all.contains ax do all := all.push ax
    IO.println s!"{{m}} {{ns.size}} constants {{all}}"
  IO.println s!"AUDITED {{modules.size}} modules {{total}} constants"
"""


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--scratch', type=Path, required=True)
    ap.add_argument('--name', required=True)
    ap.add_argument('--lean', default='lean')
    ap.add_argument('--open', default='open Erdos151')
    ap.add_argument('--roots', required=True, help='comma-separated additional modules to import (every audited module is imported)')
    ap.add_argument('--named', default='', help='comma-separated declarations for #print axioms')
    ap.add_argument('--list', type=Path, action='append', default=[])
    ap.add_argument('modules', nargs='*')
    a = ap.parse_args()
    a.roots = [r for r in a.roots.split(',') if r]
    a.named = [n for n in a.named.split(',') if n]
    if not os.environ.get('LEAN_PATH'):
        ap.error('LEAN_PATH is not set')
    names = list(a.modules)
    for f in a.list:
        names += [l.strip() for l in f.read_text().splitlines() if l.strip() and not l.startswith('#')]
    names = list(dict.fromkeys(n.removeprefix(MOD) for n in names))
    if not names:
        ap.error('no modules')
    text = TEMPLATE.format(
        imports=''.join('import ' + MOD + r + '\n' for r in list(dict.fromkeys(list(a.roots) + names))),
        open=a.open + '\n',
        named=''.join('#print axioms ' + n + '\n' for n in a.named),
        names=',\n'.join('    `' + MOD + m for m in names))
    d = a.scratch / 'audit'
    d.mkdir(parents=True, exist_ok=True)
    src = d / (a.name + '.lean')
    src.write_text(text)
    log = d / (a.name + '.log')
    t0 = time.time()
    with log.open('wb') as f:
        proc = subprocess.run([a.lean, *ARGS, str(src)], cwd=str(a.scratch), stdout=f,
                              stderr=subprocess.STDOUT)
    out = log.read_text()
    bad = [l for l in out.splitlines() if 'error' in l or 'unexpected axiom' in l]
    ok = proc.returncode == 0 and not bad and 'AUDITED' in out
    print(f'{a.name}: exit {proc.returncode} seconds {time.time() - t0:.1f} lines '
          f'{len(out.splitlines())} bad {len(bad)} {"PASS" if ok else "FAIL"}')
    for l in out.splitlines():
        if 'depends on axioms' in l or 'AUDITED' in l or 'error' in l:
            print(l)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
