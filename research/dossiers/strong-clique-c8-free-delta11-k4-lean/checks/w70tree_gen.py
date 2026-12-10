#!/usr/bin/env python3
"""Build the W70 decision trees for p = 2..7 (pickles w70tree_p{p}.pkl); see tools/w70lib.py."""
import sys, os, pickle
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
import w70lib
for p in range(2, 8):
    tr = w70lib.T(p); tree = tr.solve([None] * 21)
    print('p', p, 'leaves', w70lib.leaves(tree), dict(tr.stats), flush=True)
    pickle.dump(tree, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), f'w70tree_p{p}.pkl'), 'wb'))
