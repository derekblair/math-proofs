#!/usr/bin/env python3
"""Two size-nine lifts of a 5/5 cut would consume six pairs."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
q='    if(knownPairs+TOTAL-p-k<3)localMinimum=max(localMinimum,10);'
assert s.count(q)==1
s=s.replace(q,q+r'''
    // For a 5/5 cut of A10, an opposite 4/15 split creates two
    // size-nine lifts. They require six pairs in total. At p=0
    // the projected matching has at most five; at p=1 it needs
    // a perfect matching of all ten projected positions.
    if(SIZ==10&&a==5&&(!p||knownPairs+TOTAL-p-k<5))
      localMinimum=max(localMinimum,10);
''')
print(s,end='')
