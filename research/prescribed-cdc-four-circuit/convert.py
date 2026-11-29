"""Convert generator states to the simple standalone verification format."""
import sys
with open(sys.argv[1]) as stream:
    for line in stream:
        a, b = line.split()
        digits = int(b, 16)
        print(a, "".join(str((digits >> (3*i)) & 7) for i in range(16)))
