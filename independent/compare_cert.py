#!/usr/bin/env python3
"""Exact set comparison: independent re-enumeration vs the committed cert/ rows.

usage: compare_cert.py [indep-output] [cert-dir]

Prints, in both directions:
  * records found by the independent run that cert/ does not have  (these would
    be FALSE NEGATIVES of the original enumerator -- the point of the exercise);
  * records cert/ has that the independent run did not find (false positives of
    the original, or bugs in the independent one);
and checks the six headline records by hand.
"""
import re, sys, glob, os

HERE = os.path.dirname(os.path.abspath(__file__))
MINE = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "out_2_160.txt")
CERT = sys.argv[2] if len(sys.argv) > 2 else os.path.join(HERE, "..", "cert")

HEADLINE = [
    (106, 275204387105968945551700859, 1),
    (126, 36859713316079485808433663, 1),
    (129, 3180883073384828665489, 1),
    (136, 11665201258379042011335164, 1),
    (148, 8784118930086899149724, 1),
    (148, 192726492089012046660816823, 1),
]

def rows(lines):
    out = set()
    for l in lines:
        m = re.search(r'RESULT k=(\d+) N=(\d+) d=(\d+)', l)
        if m:
            out.add((int(m.group(1)), int(m.group(2)), int(m.group(3))))
    return out

mine = rows(open(MINE))
cert = set()
for f in sorted(glob.glob(os.path.join(CERT, "cert_k*.txt"))):
    cert |= rows(open(f))

print(f"independent rows : {len(mine)}")
print(f"cert/ rows       : {len(cert)}")

only_mine = sorted(mine - cert)
only_cert = sorted(cert - mine)
print(f"\nFOUND BY INDEPENDENT RUN, ABSENT FROM cert/  (false negatives of the original): {len(only_mine)}")
for r in only_mine: print("   k=%d N=%d d=%d" % r)
print(f"\nIN cert/, NOT FOUND BY INDEPENDENT RUN: {len(only_cert)}")
for r in only_cert: print("   k=%d N=%d d=%d" % r)

# aggregate per-k comparison
def perk(path_lines, pat):
    d = {}
    for l in path_lines:
        m = re.match(pat, l)
        if m: d[int(m.group(1))] = (int(m.group(2)), int(m.group(3)), int(m.group(4)))
    return d
a = perk(open(MINE), r'K k=(\d+) candidates=(\d+) good=(\d+) distinct_hits=(\d+)')
b = {}
for f in sorted(glob.glob(os.path.join(CERT, "cert_k*.txt"))):
    b.update(perk(open(f), r'k=(\d+) candidates=(\d+) good=(\d+) posdef_hits=(\d+)'))
agg = [k for k in b if a.get(k) != b[k]]
print(f"\nper-k (candidates, good, distinct hits): {len(b)} values of k compared, "
      f"{len(agg)} mismatches{': ' + str(agg[:10]) if agg else ''}")
print(f"total candidates independent = {sum(v[0] for v in a.values())}")
print(f"total candidates cert/       = {sum(v[0] for v in b.values())}")

print("\nsix headline records:")
for r in HEADLINE:
    print("   %-8s k=%-4d N=%d" % ("PRESENT" if r in mine else "ABSENT", r[0], r[1]))

ok = not only_mine and not only_cert and not agg and all(r in mine for r in HEADLINE)
print("\nEXACT SET COMPARISON: " + ("IDENTICAL" if ok else "DISAGREEMENT"))
sys.exit(0 if ok else 1)
