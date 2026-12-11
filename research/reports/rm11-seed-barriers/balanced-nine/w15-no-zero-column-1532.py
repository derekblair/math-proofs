#!/usr/bin/env python3
"""Independently check the v2 [26,8,10] catalogue for a zero column."""
from hashlib import sha256
from pathlib import Path
from sys import argv
from zipfile import ZipFile
p = Path(argv[1])
assert sha256(p.read_bytes()).hexdigest() == "7b5afdec256045db9b614865aa50e3029f65ebed47f313510c18fcad13bc4d61"
with ZipFile(p) as z:
    names = [n for n in z.namelist() if n.endswith("/26_8_10_aut.2_m")]
    assert len(names) == 1
    with z.open(names[0]) as f:
        n = zero = 0
        full = (1 << 26) - 1
        matrix = []
        for line in f:
            line = line.strip()
            if line.startswith(b'?'):
                assert line[1:].split()[:3] == [b'8',b'26',b'2']
                matrix = [next(f).strip() for _ in range(8)]
                assert all(len(row) == 26 and not (set(row) - {48,49}) for row in matrix)
                covered=0
                for row in matrix:
                    covered |= int(row,2)
                zero += covered!=full
                n += 1
        assert n == 563960 and zero == 0
        print(f"checked {n} published [26,8,10] representatives, {zero} with a zero column")
assert sum((12 + (1 << i) - 1) // (1 << i) for i in range(8)) == 27
