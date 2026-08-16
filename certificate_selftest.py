"""Negative controls for certificate.py.

A verifier that cannot fail is not a verifier.  This mutates a known-good
certificate one field at a time and asserts that the corresponding check
catches it, and that a MISSING certificate is refused rather than skipped --
the property `reviewer_reenumerate.py` had to learn the hard way.

Each mutation is the smallest one that could plausibly arise from a real bug:

  ndiv-1        a single divisor branch skipped              -> C2
  sigma+1       one leaf carried a wrong value               -> C3
  maxdiv/2      the largest divisor mis-formed               -> C4
  drop a k      a shard silently missing                     -> REFUSE (exit 2)
  INCOMPLETE    an overflow reported                         -> REFUSE (exit 2)
  RESULT N+1    a record off by one                          -> C5
  RESULT d+1    a deficiency mis-stated                      -> C5
  truncate      a file cut off part-way through              -> REFUSE (exit 2)
  reorder       lines shuffled                               -> PASS (order-independent
                                                                 by design, asserted)
  dupfirst      a corrupt CERT line followed by a good one   -> REFUSE (exit 2)
  delrecord     a REAL record silently dropped               -> C6
  noprov        no PROV line at all                          -> REFUSE (exit 2)
  wrongmode     run made WITHOUT --all-n                     -> REFUSE (exit 2)
  wrongsha      certificate from a different source          -> REFUSE (exit 2)
  nosummary     a per-k summary line missing                 -> REFUSE (exit 2)
  overflowed    a nonzero overflow counter with COMPLETE     -> REFUSE (exit 2)
  dupsame       an IDENTICAL duplicate CERT line             -> REFUSE (exit 2)
  badheadline   a headline record altered                    -> C7 (at kmax>=160)
  badtable      a PUBLISHED ELS93 row altered                -> C8 (at kmax>=160)
  dupsummary    an IDENTICAL duplicate summary line          -> REFUSE (exit 2)
  dupresult     an IDENTICAL duplicate RESULT row            -> REFUSE (exit 2)
  nhitsmismatch summary posdef_hits vs CERT nhits            -> REFUSE (exit 2)
  exemismatch   ONE shard built by a different binary        -> REFUSE (exit 2)
  nocc          build provenance stripped                    -> REFUSE (exit 2)
  provcopy      a clean PROV from another run pasted in      -> REFUSE (exit 2)
  renamefile    a shard whose NAME disagrees with its range  -> REFUSE (exit 2)

THIS IS A LIST OF MUTATIONS, NOT THE MUTATION SPACE.  The second external reviewer
pass asked that this be stated rather than implied, and it is stated here and
printed at the end of every run: passing every case bounds nothing about the
cases that were never written.  The last eight were added because that pass
named them; there is no reason to think the enumeration is now complete.

The last seven of the first group come from the certificate's own external reviewer pass, which
returned REJECT and named each of them. `wrongmode` is the sharpest: without
`--all-n` the emitter's MINA filter drops leaves BEFORE the certificate
accumulators see them, so C1-C4 pass unchanged while the result list is a
filtered subset -- a domain-filter failure the artifact was built to close and
originally could not see.

The last two were holes.  `dupfirst` passed because the parser did
`certs[k] = rec` and the good line overwrote the corrupt one; `delrecord`
passed because nothing checked the direction that matters -- C5 verified that
what was emitted is real, and nothing verified that what is real was emitted.
Both were found by attacking this verifier, and both are now closed (C6, and a
refusal on conflicting duplicates).

Usage: ../.venv/bin/python certificate_selftest.py [source_cert_dir]
"""

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
PY = sys.executable
VERIFIER = os.path.join(HERE, "certificate.py")


REPORT = os.path.join(HERE, "certificate-check.json")


def run(d, kmax):
    """(exit code, stdout+stderr, the JSON report the verifier wrote).

    The check NAMES live in the JSON, not in stdout -- the first version of this
    selftest grepped stdout for them, found nothing, and reported every
    mutation as NOT CAUGHT while the verifier was in fact catching all of them
    with the right exit code.  Read the artifact, not the console."""
    if os.path.exists(REPORT):
        os.remove(REPORT)
    p = subprocess.run([PY, VERIFIER, d, "--kmax", str(kmax)],
                       capture_output=True, text=True)
    rep = json.load(open(REPORT)) if os.path.exists(REPORT) else {}
    return p.returncode, p.stdout + p.stderr, rep


def mutate(src_text, kind):
    lines = src_text.splitlines(keepends=True)
    if kind == "truncate":                 # cut the file part-way through
        cut = next(i for i, l in enumerate(lines) if l.startswith("CERT k=31"))
        return "".join(lines[:cut])
    if kind == "reorder":                  # shuffle: must not matter
        return "".join(reversed(lines))
    if kind == "dupfirst":                 # corrupt line BEFORE the good one
        out = []
        for l in lines:
            m = re.match(r"^CERT k=40 ndiv=(\d+) (.*)$", l)
            if m:
                out.append(f"CERT k=40 ndiv={int(m.group(1)) - 1} {m.group(2)}\n")
            out.append(l)
        return "".join(out)
    if kind == "delrecord":                # a REAL hit silently dropped
        return "".join(l for l in lines
                       if not re.match(r"^\s*RESULT k=42 N=96622", l))
    if kind == "noprov":
        return "".join(l for l in lines if not l.startswith("PROV "))
    if kind == "wrongmode":
        return "".join(l.replace("mode=all-n", "mode=min-n-2k")
                       if l.startswith("PROV ") else l for l in lines)
    if kind == "wrongsha":
        return "".join(re.sub(r"src_sha256=\S+", "src_sha256=" + "0" * 64, l)
                       if l.startswith("PROV ") else l for l in lines)
    if kind == "nosummary":
        return "".join(l for l in lines if not re.match(r"^k=30 candidates=", l))
    if kind == "overflowed":
        return "".join(l.replace("overflow=0 COMPLETE", "overflow=7 COMPLETE")
                       if re.match(r"^k=30 candidates=", l) else l for l in lines)
    if kind == "dupsame":
        out = []
        for l in lines:
            out.append(l)
            if l.startswith("CERT k=40 "):
                out.append(l)                      # byte-identical duplicate
        return "".join(out)
    if kind == "badheadline":
        return "".join(l.replace("N=275204387105968945551700859",
                                 "N=275204387105968945551700860")
                       if "RESULT k=106" in l else l for l in lines)
    # ---- cases added after the second external reviewer pass named them ----
    if kind == "badtable":
        # a PUBLISHED Table 3 row altered: C8 must notice that the certified
        # rows no longer reproduce ELS93 under the rule C7 uses
        return "".join(l.replace("N=692222", "N=692223")
                       if re.match(r"^\s*RESULT k=46 ", l) else l for l in lines)
    if kind == "dupsummary":            # a byte-identical duplicate SUMMARY
        out = []
        for l in lines:
            out.append(l)
            if re.match(r"^k=30 candidates=", l):
                out.append(l)
        return "".join(out)
    if kind == "dupresult":             # a byte-identical duplicate RESULT row
        out = []
        for l in lines:
            out.append(l)
            if re.match(r"^\s*RESULT k=42 N=96622", l):
                out.append(l)
        return "".join(out)
    if kind == "nhitsmismatch":         # summary hit count vs CERT nhits
        return "".join(re.sub(r"posdef_hits=(\d+)",
                              lambda m: f"posdef_hits={int(m.group(1)) + 1}", l)
                       if re.match(r"^k=30 candidates=", l) else l for l in lines)
    if kind == "exemismatch":           # ONE shard from a different binary
        return "".join(re.sub(r"exe_sha256=\S+", "exe_sha256=" + "f" * 64, l)
                       if l.startswith("PROV ") and " kmin=130 " in l else l
                       for l in lines)
    if kind == "nocc":                  # build provenance stripped
        return "".join(l for l in lines if not l.startswith("PROVCC "))
    if kind == "provcopy":              # a clean PROV from ANOTHER run pasted in
        out = []
        for l in lines:
            if l.startswith("PROV ") and " kmin=126 " in l:
                l = (l.replace("kmin=126", "kmin=2").replace("kmax=126", "kmax=125")
                      .replace(" 126 126 ", " 2 125 "))
            out.append(l)
        return "".join(out)
    if kind == "renamefile":
        return "".join(lines)           # handled by the caller, which renames
    # ---- cases added after the FOURTH pass, which found each of these live ----
    if kind == "moveresult":            # a RESULT row moved to the wrong shard
        if any(l.startswith("PROV ") and " kmin=126 " in l for l in lines):
            return "".join(lines) + "  RESULT k=42 N=96622 d=2\n"
        return "".join(l for l in lines
                       if not re.match(r"^\s*RESULT k=42 N=96622", l))
    if kind == "movesummary":           # a summary line in the wrong shard
        if any(l.startswith("PROV ") and " kmin=127 " in l for l in lines):
            return "".join(lines) + ("k=200 candidates=1 good=1 posdef_hits=0 "
                                     "overflow=0 COMPLETE\n")
        return "".join(lines)
    if kind == "badcc":                 # one shard built by another compiler
        return "".join("PROVCC Some Other Compiler 1.0\n"
                       if l.startswith("PROVCC ") else l for l in lines) \
            if any(l.startswith("PROV ") and " kmin=128 " in l for l in lines) \
            else "".join(lines)
    if kind == "exeunavailable":        # every shard declares a non-digest
        return "".join(re.sub(r"exe_sha256=\S+", "exe_sha256=unavailable", l)
                       if l.startswith("PROV ") else l for l in lines)
    out = []
    done = False
    for ln in lines:
        if not done:
            m = re.match(r"^CERT k=(\d+) ", ln)
            if m and int(m.group(1)) == 30:
                # Modify ONE field in place and preserve every other field.  An
                # earlier version rewrote the line in the old four-field format,
                # which dropped the hit counter and made C6 refuse before the
                # intended check could fire -- the mutation was malformed, not
                # the verifier wrong.
                def bump(field, delta=1, half=False):
                    def r(mm):
                        v = int(mm.group(1))
                        return f"{field}={v // 2 if half else v + delta}"
                    return re.sub(rf"{field}=(\d+)", r, ln, count=1)
                if kind == "ndiv":
                    ln = bump("ndiv", -1); done = True
                elif kind == "sigma":
                    ln = bump("sigma", +1); done = True
                elif kind == "maxdiv":
                    ln = bump("maxdiv", half=True); done = True
                elif kind == "drop":
                    done = True; continue
            m2 = re.match(r"^k=(\d+) candidates=(\d+) good=(\d+) posdef_hits=(\d+) "
                          r"overflow=(\d+) COMPLETE", ln)
            if m2 and kind == "incomplete" and int(m2.group(1)) == 30:
                ln = ln.replace("overflow=0 COMPLETE", "overflow=3 INCOMPLETE"); done = True
            m3 = re.match(r"^\s*RESULT k=(\d+) N=(\d+) d=(\d+)", ln)
            if m3 and kind in ("resultN", "resultD") and int(m3.group(1)) >= 10:
                k, N, d = m3.group(1), int(m3.group(2)), int(m3.group(3))
                if kind == "resultN":
                    ln = f"  RESULT k={k} N={N+1} d={d}\n"
                else:
                    ln = f"  RESULT k={k} N={N} d={d+1}\n"
                done = True
        out.append(ln)
    assert done, f"mutation {kind} found nothing to change"
    return "".join(out)


def main():
    src = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "cert")
    kmax = int(sys.argv[2]) if len(sys.argv) > 2 else 60

    # MUTATE A REAL SHARD DIRECTORY, NOT A CONCATENATION.  The earlier version
    # merged every shard into one file and kept a single PROV line, which is
    # exactly the shape the second reviewer pass called unsound: one clean PROV
    # authenticating an arbitrary bag of lines.  Now that each shard must carry
    # its own provenance, and its file name and declared range must agree with
    # its contents, the selftest has to work on the production layout.  Each
    # mutation is applied to whichever shard contains its target.
    assert os.path.isdir(src), f"{src} must be a directory of shards"
    parts = sorted(f for f in os.listdir(src) if f.endswith(".txt"))
    assert parts, f"no .txt certificate files in {src}"

    print("baseline (unmutated) must PASS:")
    rc, out, rep = run(src, kmax)
    print(f"  exit {rc}  ->  {'PASS' if rc == 0 else 'UNEXPECTED FAILURE'}")
    if rc != 0:
        print(out[-2000:])
        sys.exit(1)

    cases = [("ndiv", "C2_branch_count", 1), ("sigma", "C3_leaf_values", 1),
             ("maxdiv", "C4_maxdiv", 1), ("drop", None, 2),
             ("incomplete", None, 2), ("resultN", "C5", 1),
             ("resultD", "C5", 1), ("truncate", None, 2),
             ("reorder", "PASS", 0), ("dupfirst", None, 2),
             ("delrecord", "C6", 1), ("noprov", None, 2),
             ("wrongmode", None, 2), ("wrongsha", None, 2),
             ("nosummary", None, 2), ("overflowed", None, 2),
             ("dupsame", None, 2),
             # added after the second reviewer pass named them
             ("dupsummary", None, 2), ("dupresult", None, 2),
             ("nhitsmismatch", None, 2), ("exemismatch", None, 2),
             ("nocc", None, 2), ("provcopy", None, 2), ("renamefile", None, 2),
             # added after the fourth pass found each of these live
             ("moveresult", None, 2), ("movesummary", None, 2),
             ("badcc", None, 2), ("exeunavailable", None, 2),
             ("noc8dep", None, 2)]
    if kmax >= 160:
        cases.append(("badheadline", "C7", 1))
        cases.append(("badtable", "C8", 1))
    allok = True
    print("\nmutations, each must be CAUGHT:")
    for kind, expect, want_rc in cases:
        d = tempfile.mkdtemp()
        try:
            changed = 0
            for f in parts:
                text = open(os.path.join(src, f)).read()
                try:
                    out_text = mutate(text, kind)
                except (AssertionError, StopIteration):
                    out_text = text            # nothing in this shard to change
                if out_text != text:
                    changed += 1
                open(os.path.join(d, f), "w").write(out_text)
            if kind == "noc8dep":
                # C8 was silently skipped when its data module was absent, and
                # the verifier still printed VERIFIED.  Hiding the module must
                # now be fatal.  (external reviewer pass 4.)
                hidden = os.path.join(HERE, "els93_domain.py")
                stash = hidden + ".selftest-hidden"
                os.rename(hidden, stash)
                try:
                    rc, out, rep = run(d, kmax)
                finally:
                    os.rename(stash, hidden)
                caught = rc == want_rc and "REFUSING" in out
                allok = allok and caught
                print(f"  {kind:>13}  exit {rc} (want {want_rc})  by "
                      f"{'refused':<18} {'CAUGHT' if caught else '*** NOT CAUGHT ***'}")
                continue
            if kind == "renamefile":
                # a shard whose file name disagrees with the range it declares
                os.rename(os.path.join(d, "cert_k130.txt"),
                          os.path.join(d, "cert_k131.txt.bak"))
                os.rename(os.path.join(d, "cert_k131.txt"),
                          os.path.join(d, "cert_k130.txt.tmp"))
                os.rename(os.path.join(d, "cert_k131.txt.bak"),
                          os.path.join(d, "cert_k131.txt"))
                os.rename(os.path.join(d, "cert_k130.txt.tmp"),
                          os.path.join(d, "cert_k130.txt"))
                changed = 1                    # contents swapped between names
            if kind != "noc8dep":
                assert changed, f"mutation {kind} changed nothing"
            rc, out, rep = run(d, kmax)
            caught = rc == want_rc
            if expect is None:
                right = "REFUSING" in out
            elif expect == "PASS":
                right = True
            elif expect == "C5":
                right = bool(rep.get("C5_records_failing"))
            elif expect == "C6":
                right = bool(rep.get("C6_hit_list", {}).get("mismatches"))
            elif expect == "C7":
                right = rep.get("C7_headline_records", {}).get("match") is False
            elif expect == "C8":
                right = rep.get("C8_published_table_reproduced",
                                {}).get("match") is False
            else:
                fails = rep.get("failures", [])
                right = any(f.get(expect) is False for f in fails)
            good = caught and right
            allok = allok and good
            which = ("refused" if expect is None else
                     expect if right else "wrong check fired")
            print(f"  {kind:>13}  exit {rc} (want {want_rc})  by {which:<18} "
                  f"{'CAUGHT' if good else '*** NOT CAUGHT ***'}")
            if not good:
                print("   ", out.strip().splitlines()[-3:])
        finally:
            shutil.rmtree(d, ignore_errors=True)

    print("\nSELFTEST:", "every mutation caught" if allok
          else "A MUTATION SLIPPED THROUGH")
    print("This is a LIST of mutations, not the mutation SPACE.  "
          f"{len(cases)} cases pass; nothing here bounds what was not tried.")
    sys.exit(0 if allok else 1)


if __name__ == "__main__":
    main()
