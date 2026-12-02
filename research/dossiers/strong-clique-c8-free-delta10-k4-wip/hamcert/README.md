# hamcert (native, Neon review pending)
Used: `build8d.py` (writes tree8d.pkl in ~9 s, not shipped because it regenerates byte-identically) and then
`gen8.py` (reads tree8d.pkl and writes lean/src/K4D10Y/H8/*.lean and H8_MODULES.txt).
Unused (earlier prototypes, kept only for the record): build8.py, build8b.py, build8c.py, build8e.py, and their pickles
tree8*.pkl other than tree8d.pkl. gen8.py does not read any of them.
Recipe: `python3 build8d.py && python3 gen8.py`, then build the modules listed in H8_MODULES.txt (gen43cert/buildM2.sh).
