#!/usr/bin/env python3
"""Audit the compiled pure.cc wheel against direct prime-square residues.

The generated translation unit changes only pure.cc's entry-point name, so its
actual wheel_q function is tested. Artifacts are retained in the required output
directory. No assertion is disabled. Pass --large for the full pure48 domain.
"""
import argparse
import hashlib
import json
from pathlib import Path
import shlex
import subprocess
import time

HARNESS = r'''
// Independent oracle: no product modulus and no narrowing conversion.
static bool direct_wheel(U n) {
  for (V p : {7,13,19,31,37,43,61})
    if (n%p == 0 && n%(p*p) != 0) return false;
  return true;
}
// Deliberately reproduce the shipped uint64 overflow for the before/after census.
static bool shipped_wheel(U n) {
  constexpr V wrapped=49ULL*169*361*961*1369*1849*3721;
  return direct_wheel(n%wrapped);
}
static void point_checks() {
  const U exact=parse("27059103482512229401");
  const U maxq=U(10000000000000000ULL)*10000000000000000ULL+10000000000000000ULL+1;
  const U two64=U(1)<<64;
  vector<U> cases={0,1,exact-1,exact,exact+1,two64-1,two64,two64+1,maxq-1,maxq};
  const U powerful13=pw(13,18),square=pw(3000000002ULL,2);
  cases.push_back(powerful13); cases.push_back(square);
  assert(!shipped_wheel(powerful13) && !shipped_wheel(square));
  assert(wheel_q(powerful13) && wheel_q(square));
  for (V p : {7,13,19,31,37,43,61}) {
    cases.push_back(p); cases.push_back(p*p);
    cases.push_back(exact+p); cases.push_back(exact+p*p);
    cases.push_back((maxq/exact-1)*exact+p);
    cases.push_back((maxq/exact-1)*exact+p*p);
  }
  for (U n : cases) assert(wheel_q(n)==direct_wheel(n));
  // Deterministic samples spanning the executable's full quadratic input range.
  U seed=1;
  for (unsigned i=0;i<100000;++i) {
    seed=seed*U(6364136223846793005ULL)+1442695040888963407ULL;
    U n=seed%maxq;
    assert(wheel_q(n)==direct_wheel(n));
  }
  cout << "POINTS boundaries=" << cases.size() << " samples=100000 mismatches=0"
       << " powerful_13_18=" << out(powerful13) << " square=" << out(square) << endl;
}
static void domain(V AH,bool rev) {
  const V L=rev?3:1,H=rev?AH+1:AH-1;
  const auto ss=sf(rt(H,3));
  V candidates=0,old_pass=0,fixed_pass=0,direct_pass=0;
  V old_false_reject=0,old_false_accept=0,fixed_false_reject=0,fixed_false_accept=0,restored=0;
  U checksum=0;
  for(V three=1;three<=H;) {
    const V smallL=(L+three-1)/three,smallH=H/three;
    for(V v:ss) {
      if(v%3==0)continue;
      const V v3=v*v*v;if(v3>smallH)break;
      const V lo=rt((smallL-1)/v3,2)+1,hi=rt(smallH/v3,2);
      for(V u=lo;u<=hi;++u) {
        if(u%3==0)continue;
        const V m=three*v3*u*u,a=rev?m-1:m+1;
        const U raw=U(a)*a+(rev?-U(a):U(a))+1,n=three>1?raw/3:raw;
        ++candidates;checksum+=a;
        const bool old=shipped_wheel(n),fixed=wheel_q(n),correct=direct_wheel(n);
        old_pass+=old;fixed_pass+=fixed;direct_pass+=correct;
        old_false_reject+=correct&&!old;old_false_accept+=old&&!correct;
        fixed_false_reject+=correct&&!fixed;fixed_false_accept+=fixed&&!correct;
        restored+=correct&&!old&&fixed;
      }
    }
    if(three>H/3)break;three*=3;
  }
  cout << "DOMAIN " << (rev?"rev":"fwd") << " 2 " << AH
       << " candidates=" << candidates << " checksum=" << out(checksum)
       << " shipped_pass=" << old_pass << " fixed_pass=" << fixed_pass << " direct_pass=" << direct_pass
       << " shipped_false_reject=" << old_false_reject << " shipped_false_accept=" << old_false_accept
       << " fixed_false_reject=" << fixed_false_reject << " fixed_false_accept=" << fixed_false_accept
       << " restored=" << restored << endl;
  assert(fixed_false_reject==0 && fixed_false_accept==0 && restored==old_false_reject);
  assert(fixed_pass==old_pass-old_false_accept+old_false_reject);
  if(!rev && AH==10000000000000ULL) {
    assert(candidates==9050013 && checksum==parse("30200656241816526905"));
    assert(old_pass==6321261 && direct_pass==4464190 && old_false_reject==1303743 && old_false_accept==3160814);
  }
  if(rev && AH==1000000000000ULL) {
    assert(candidates==2855849 && checksum==parse("953530094138715096"));
    assert(old_pass==1968737 && old_false_reject==393766);
  }
  if(!rev && AH==10000000000000000ULL) {
    assert(candidates==287066780 && checksum==parse("957228343156998067013971"));
    assert(old_pass==201662151 && old_false_reject==42105420);
  }
}
int main(int argc,char**argv) {
  assert(argc==1 || (argc==2 && string(argv[1])=="--large"));
  point_checks();
  domain(10000000000000ULL,false);
  domain(1000000000000ULL,true);
  if(argc==2)domain(10000000000000000ULL,false);
}
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--source', type=Path, default=Path(__file__).with_name('pure.cc'))
    parser.add_argument('--large', action='store_true')
    parser.add_argument('--cxx', default='g++')
    args = parser.parse_args()
    src = args.source.resolve()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    code = src.read_text()
    signature = 'int main(int argc,char**argv)'
    assert code.count(signature) == 1
    generated = out/'wheel_audit.cc'
    generated.write_text(code.replace(signature, 'int pure_search_main(int argc,char**argv)') + HARNESS)
    binary = out/'wheel_audit'
    commands = [
        [args.cxx, '-std=c++17', '-O3', '-I', str(src.parent), str(generated), '-o', str(binary), '-lgmpxx', '-lgmp'],
        [str(binary)] + (['--large'] if args.large else []),
    ]
    records = []
    for name, command in zip(('build', 'domain'), commands):
        print('RUN ' + shlex.join(command), flush=True)
        start = time.monotonic()
        with (out/f'{name}.log').open('w') as log:
            result = subprocess.run(command, text=True, stdout=log, stderr=subprocess.STDOUT)
        records.append({'command': command, 'exit': result.returncode, 'seconds': time.monotonic()-start})
        metadata = {'source': str(src), 'source_sha256': hashlib.sha256(src.read_bytes()).hexdigest(),
                    'generated_sha256': hashlib.sha256(generated.read_bytes()).hexdigest(), 'runs': records}
        if binary.exists():
            metadata['binary_sha256'] = hashlib.sha256(binary.read_bytes()).hexdigest()
        (out/'evidence.json').write_text(json.dumps(metadata, indent=2)+'\n')
        print((out/f'{name}.log').read_text(), end='')
        print('EXIT ' + str(result.returncode), flush=True)
        if result.returncode:
            raise SystemExit(result.returncode)


if __name__ == '__main__':
    main()
