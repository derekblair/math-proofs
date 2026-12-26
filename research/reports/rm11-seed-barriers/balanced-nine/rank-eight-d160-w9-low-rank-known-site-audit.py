#!/usr/bin/env python3
"""Export every local projected correction set for a separate span count."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
a='    const auto flats=allLowSupports(C);'
assert s.count(a)==1
s=s.replace(a,a+r'''
    if(getenv("R9_LOW_KNOWN_TRACE")){
     printf("KNOWN");
     for(int x:C)printf(" %d",x);
     puts("");
    }''')
print(s,end='')
