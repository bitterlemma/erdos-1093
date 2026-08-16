/*
 * Complete enumeration of all good binomial coefficients C(N,k) with positive
 * deficiency, for a given k, over ALL N -- relative to an explicitly derived
 * finite bound.
 *
 * PROVENANCE OF THE BOUND (this is the whole point; nothing here is heuristic):
 *
 *   Erdos-Lacampagne-Selfridge, "Estimates of the least prime factor of a
 *   binomial coefficient", Math. Comp. 61 (1993) 215-224.
 *
 *   Conventions: for 1 <= i <= k write N-k+i = a_i b_i with p|a_i => p <= k and
 *   p|b_i => p > k.  C(N,k) is "good" iff its least prime factor exceeds k, iff
 *   prod a_i = k!.  The deficiency d(N,k) = #{ i : b_i = 1 }.
 *
 *   ELS Lemma 1 (Kummer/Lucas): p does not divide C(N,k) iff every base-p digit
 *   of N is >= the corresponding base-p digit of k.
 *
 *   ELS Lemma 2: if C(N,k) is good then a_i | i*C(k,i).
 *
 *   CAP (derived here from Lemma 1, and verified empirically in
 *   lemma2_check.py): if p^v | a_i then p^v <= k.  Proof: p^v | a_i means
 *   N == (k-i) mod p^v, hence the low v base-p digits of N are those of
 *   j := k-i.  Lemma 1 forces digit_t(j) >= digit_t(k) for all t < v.  If
 *   p^v > k then k < p^v so all of k's nonzero digits sit below position v,
 *   whence j dominates k digitwise and so j >= k -- contradicting j = k-i < k
 *   for i >= 1.
 *
 * THE ENUMERATION.  If d(N,k) >= 1 then b_i = 1 for some i, i.e.
 *   N - k + i = a_i,  with  a_i | D_i := gcd( i*C(k,i), prod_p p^floor(log_p k) ).
 * So every such N has the form  N = a + k - i  with 1 <= i <= k and a | D_i.
 * We enumerate every divisor of every D_i, test goodness by Lemma 1, and report
 * the survivors with their deficiency.  The enumeration is COMPLETE relative to
 * Lemma 2 + CAP, and those are theorems, not assumptions.
 *
 * Prime exponents of D_i are obtained by Legendre's formula, so the big
 * number i*C(k,i) is never formed.  enumerate.c uses unsigned __int128, which
 * bounds usable k at 125; THIS FILE uses a 256-bit type, moving that ceiling
 * to k ~ 253 (max a_i ~ 0.4 * 2^k * sqrt(k), ELS Theorem 3), so that the limit
 * on k becomes compute rather than word size.  Every "overflow" below means
 * past 2^256; the 2^128 figures that used to appear in these comments were
 * left over from enumerate.c and were simply wrong here.  (Cross-referee pass
 * 2, 2026-08-13.)
 *
 * Build:  cc -O3 -march=native -o enumerate256 enumerate256.c
 * Usage:  ./enumerate256 <kmin> <kmax> [--min-n-2k|--all-n]
 *
 * ---------------------------------------------------------------------------
 * THIS IS THE CERTIFICATE BUILD.  It is enumerate256.c plus instrumentation
 * only -- no change to what is enumerated, so its RESULT lines must be
 * byte-identical to the plain build's, and that identity is itself a check.
 *
 * It emits one CERT line per k carrying three quantities a verifier can
 * recompute from k alone, in closed form, in microseconds:
 *
 *   ndiv   the number of divisor leaves visited     -> must equal sum_i tau(D_i)
 *   sigma  sum of every divisor visited, mod M      -> must equal sum_i sigma(D_i) mod M
 *   maxdiv the largest divisor formed               -> must equal max_i D_i
 *
 * ndiv alone pins the branch structure; a bug that multiplied by the wrong
 * prime keeps tau and changes sigma, so sigma pins the VALUES.  maxdiv is the
 * empirical half of the no-overflow proof: the recursion's accumulator only
 * ever holds divisors of D_i, so max_i D_i bounds every intermediate, and
 * max_i D_i < 2^256 for all k <= 253 (certificate.py, check C1).
 * ------------------------------------------------------------------------- */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#ifdef __APPLE__
#include <mach-o/dyld.h>          /* _NSGetExecutablePath */
#else
#include <unistd.h>               /* readlink("/proc/self/exe") */
#endif

/* ---- SHA-256, so the emitter can hash its own executable image ---------
 * Written in here rather than pulled from a library so that the emitter has
 * no external dependency and the hash is computed by code a referee can read.
 * WHAT THIS DOES AND DOES NOT ESTABLISH is set out at the PROVENANCE note in
 * main() -- it is a binding, not an authentication, and the difference
 * matters.                                                                  */
typedef struct { uint32_t s[8]; uint64_t len; uint8_t buf[64]; size_t n; } sha256_t;

static const uint32_t SHA_K[64] = {
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};

#define ROR32(x, n) (((x) >> (n)) | ((x) << (32 - (n))))

static void sha256_block(sha256_t *c, const uint8_t *p) {
    uint32_t w[64], a, b, d, e, f, g, h, t1, t2, cc;
    for (int i = 0; i < 16; i++)
        w[i] = ((uint32_t)p[4*i] << 24) | ((uint32_t)p[4*i+1] << 16)
             | ((uint32_t)p[4*i+2] << 8) | (uint32_t)p[4*i+3];
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = ROR32(w[i-15],7) ^ ROR32(w[i-15],18) ^ (w[i-15] >> 3);
        uint32_t s1 = ROR32(w[i-2],17) ^ ROR32(w[i-2],19) ^ (w[i-2] >> 10);
        w[i] = w[i-16] + s0 + w[i-7] + s1;
    }
    a=c->s[0]; b=c->s[1]; cc=c->s[2]; d=c->s[3];
    e=c->s[4]; f=c->s[5]; g=c->s[6]; h=c->s[7];
    for (int i = 0; i < 64; i++) {
        uint32_t S1 = ROR32(e,6) ^ ROR32(e,11) ^ ROR32(e,25);
        uint32_t ch = (e & f) ^ (~e & g);
        t1 = h + S1 + ch + SHA_K[i] + w[i];
        uint32_t S0 = ROR32(a,2) ^ ROR32(a,13) ^ ROR32(a,22);
        uint32_t maj = (a & b) ^ (a & cc) ^ (b & cc);
        t2 = S0 + maj;
        h=g; g=f; f=e; e=d+t1; d=cc; cc=b; b=a; a=t1+t2;
    }
    c->s[0]+=a; c->s[1]+=b; c->s[2]+=cc; c->s[3]+=d;
    c->s[4]+=e; c->s[5]+=f; c->s[6]+=g; c->s[7]+=h;
}

static void sha256_init(sha256_t *c) {
    static const uint32_t iv[8] = {0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
                                   0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
    memcpy(c->s, iv, sizeof iv);
    c->len = 0; c->n = 0;
}

static void sha256_update(sha256_t *c, const uint8_t *p, size_t len) {
    c->len += len;
    while (len) {
        size_t take = 64 - c->n;
        if (take > len) take = len;
        memcpy(c->buf + c->n, p, take);
        c->n += take; p += take; len -= take;
        if (c->n == 64) { sha256_block(c, c->buf); c->n = 0; }
    }
}

static void sha256_hex(sha256_t *c, char *out) {
    uint64_t bits = c->len * 8;
    c->buf[c->n++] = 0x80;
    if (c->n > 56) {
        while (c->n < 64) c->buf[c->n++] = 0;
        sha256_block(c, c->buf);
        c->n = 0;
    }
    while (c->n < 56) c->buf[c->n++] = 0;
    for (int i = 0; i < 8; i++) c->buf[56 + i] = (uint8_t)(bits >> (56 - 8*i));
    sha256_block(c, c->buf);
    for (int i = 0; i < 8; i++) sprintf(out + 8*i, "%08x", c->s[i]);
    out[64] = 0;
}

/* hex sha256 of a file; leaves `out` untouched and returns 0 on failure */
static int sha256_file(const char *path, char *out) {
    FILE *f = fopen(path, "rb");
    if (!f) return 0;
    sha256_t c; sha256_init(&c);
    uint8_t buf[65536]; size_t r;
    while ((r = fread(buf, 1, sizeof buf, f)) > 0) sha256_update(&c, buf, r);
    fclose(f);
    sha256_hex(&c, out);
    return 1;
}

/* ---- 256-bit unsigned, little-endian 4x64 -----------------------------
 * Replaces unsigned __int128 so that k is limited by COMPUTE rather than by
 * arithmetic width.  Every operand here is either a big or a small scalar
 * (a prime <= k, or k+i), so only mul/div/mod/add/cmp by a small suffice.
 * This file must reproduce enumerate.c exactly on its whole valid range;
 * that agreement is the check on this arithmetic (LEARNINGS rule 22).       */
typedef struct { uint64_t l[4]; } big;

static inline big big_small(uint64_t v) { big x = {{v, 0, 0, 0}}; return x; }

/* x *= m ; returns 0 on overflow past 2^256 */
static inline int big_mul_small(big *x, uint64_t m) {
    unsigned __int128 carry = 0;
    for (int i = 0; i < 4; i++) {
        unsigned __int128 t = (unsigned __int128)x->l[i] * m + carry;
        x->l[i] = (uint64_t)t;
        carry = t >> 64;
    }
    return carry == 0;
}

/* x += m ; returns 0 on overflow */
static inline int big_add_small(big *x, uint64_t m) {
    unsigned __int128 carry = m;
    for (int i = 0; i < 4 && carry; i++) {
        unsigned __int128 t = (unsigned __int128)x->l[i] + carry;
        x->l[i] = (uint64_t)t;
        carry = t >> 64;
    }
    return carry == 0;
}

/* q = x / m, returns x % m */
static inline uint64_t big_divmod_small(const big *x, uint64_t m, big *q) {
    unsigned __int128 rem = 0;
    for (int i = 3; i >= 0; i--) {
        unsigned __int128 t = (rem << 64) | x->l[i];
        q->l[i] = (uint64_t)(t / m);
        rem = t % m;
    }
    return (uint64_t)rem;
}

static inline uint64_t big_mod_small(const big *x, uint64_t m) {
    unsigned __int128 rem = 0;
    for (int i = 3; i >= 0; i--) rem = (((rem << 64) | x->l[i]) % m);
    return (uint64_t)rem;
}

static inline int big_lt_small(const big *x, uint64_t m) {
    return x->l[3] == 0 && x->l[2] == 0 && x->l[1] == 0 && x->l[0] < m;
}
static inline int big_is_one(const big *x) {
    return x->l[0] == 1 && x->l[1] == 0 && x->l[2] == 0 && x->l[3] == 0;
}
static inline int big_eq(const big *a, const big *b) {
    return a->l[0] == b->l[0] && a->l[1] == b->l[1]
        && a->l[2] == b->l[2] && a->l[3] == b->l[3];
}
static inline int big_gt(const big *a, const big *b) {
    for (int i = 3; i >= 0; i--) if (a->l[i] != b->l[i]) return a->l[i] > b->l[i];
    return 0;
}
/* low 64 bits suffice for the base-2 subset test since k < 2^64 */
static inline uint64_t big_low(const big *x) { return x->l[0]; }

#define MAXK 200
#define MAXP 64

static int primes[MAXP], nprimes;
static int cap[MAXP];        /* floor(log_p k) */
static int expo[MAXP];       /* v_p(D_i) for the current i */


static int K;
static uint64_t MINA;        /* smallest admissible a (enforces N >= 2k) */
static long long n_candidates, n_good, n_posdef;
/* ---- certificate accumulators (instrumentation only) ---- */
/* 2^61 - 1, prime.  The file's existing big_mod_small is reused rather than a
 * second copy written: it reduces by Horner over the limbs and is correct for
 * any modulus below 2^64, which is the property this needs. */
#ifndef SRC_SHA256
#define SRC_SHA256 "unbound"
#endif
#ifndef BUILD_CMD
#define BUILD_CMD "unbound"
#endif
#ifdef __VERSION__
#define COMPILER_ID __VERSION__
#else
#define COMPILER_ID "unknown"
#endif
#if defined(__aarch64__) || defined(__arm64__)
#define ARCH "arm64"
#elif defined(__x86_64__)
#define ARCH "x86_64"
#else
#define ARCH "unknown"
#endif
#define CERT_M 2305843009213693951ULL
static long long n_leaves;                 /* every leaf, before any filter */
static uint64_t  cert_sigma;               /* sum of all divisors, mod CERT_M */
static big       cert_maxdiv;              /* largest divisor formed */
static long long n_overflow;  /* divisors skipped because they exceed 2^256 */

/* ---- output collection ---------------------------------------------- */
#define MAXHITS 100000
static big hitN[MAXHITS];
static int hitD[MAXHITS];
static int nhits;

static void print_big(char *buf, big v) {
    char tmp[96];
    int p = 0;
    if (big_lt_small(&v, 1)) { strcpy(buf, "0"); return; }
    while (!big_lt_small(&v, 1)) {
        big q;
        uint64_t r = big_divmod_small(&v, 10, &q);
        tmp[p++] = '0' + (int)r;
        v = q;
    }
    for (int i = 0; i < p; i++) buf[i] = tmp[p - 1 - i];
    buf[p] = 0;
}

static void sieve(int n) {
    nprimes = 0;
    for (int i = 2; i <= n; i++) {
        int isp = 1;
        for (int j = 2; (long long)j * j <= i; j++) if (i % j == 0) { isp = 0; break; }
        if (isp) primes[nprimes++] = i;
    }
}

/* ELS Lemma 1: p does not divide C(N,k) iff every base-p digit of N is >= that of k. */
static inline int good_p(const big *N, int k, int p) {
    if (p == 2) {
        /* digits are bits: k's bits must be a subset of N's bits */
        return ((big_low(N) & (uint64_t)k) == (uint64_t)k);
    }
    big n_ = *N, q;
    int k_ = k;
    while (k_) {
        if ((int)big_divmod_small(&n_, (uint64_t)p, &q) < k_ % p) return 0;
        n_ = q;
        k_ /= p;
    }
    return 1;
}

static inline int is_good(const big *N, int k) {
    for (int t = 0; t < nprimes; t++)
        if (!good_p(N, k, primes[t])) return 0;
    return 1;
}

/* deficiency: number of i in [1,k] with N-k+i entirely composed of primes <= k */
static int deficiency(const big *N, int k) {
    int d = 0;
    for (int i = 1; i <= k; i++) {
        /* m = N - k + i, with i <= k so the shift is a subtraction of (k-i) */
        big m = *N, q;
        uint64_t sub = (uint64_t)(k - i);
        if (sub) {  /* m -= sub, borrow-propagating */
            unsigned __int128 borrow = sub;
            for (int j = 0; j < 4 && borrow; j++) {
                unsigned __int128 cur = m.l[j];
                if (cur >= borrow) { m.l[j] = (uint64_t)(cur - borrow); borrow = 0; }
                else { m.l[j] = (uint64_t)(cur + ((unsigned __int128)1 << 64) - borrow); borrow = 1; }
            }
        }
        for (int t = 0; t < nprimes; t++) {
            uint64_t p = (uint64_t)primes[t];
            while (big_mod_small(&m, p) == 0) { big_divmod_small(&m, p, &q); m = q; }
            if (big_is_one(&m)) break;
        }
        if (big_is_one(&m)) d++;
    }
    return d;
}

/* Legendre: v_p(m!) */
static int vp_fact(int m, int p) {
    int v = 0;
    long long q = p;
    while (q <= m) { v += m / q; if (q > m / p) break; q *= p; }
    return v;
}

static void recurse(int idx, big a, int shift) {
    if (idx == nprimes) {
        n_leaves++;
        cert_sigma = (cert_sigma + big_mod_small(&a, CERT_M)) % CERT_M;
        if (big_gt(&a, &cert_maxdiv)) cert_maxdiv = a;
        if (big_lt_small(&a, MINA)) return;
        n_candidates++;
        big N = a;
        /* The ONLY other fallible arithmetic site.  N = a + (k-i) <= max_i D_i
         * + k, which the certificate's C1 proves is below 2^256 for every
         * k <= 253 -- so this cannot fire in range.  It was previously
         * UNCHECKED, which meant the proof had to cover a site the code did
         * not report on; now the code reports on it too. */
        if (!big_add_small(&N, (uint64_t)shift)) { n_overflow++; return; }
        if (!is_good(&N, K)) return;
        /* deficiency() subtracts on the limbs with no underflow check.  Its
         * precondition is N >= k, which holds because C(N,k) = 0 for N < k and
         * zero is not good -- so is_good above has already excluded it.  The
         * precondition is asserted rather than left implicit: the referee was
         * right that the site exists and must be justified, not hidden. */
        if (big_lt_small(&N, (uint64_t)K)) {
            fprintf(stderr, "PRECONDITION VIOLATED: N < k at k=%d\n", K);
            exit(3);
        }
        n_good++;
        int d = deficiency(&N, K);
        if (d >= 1) {
            n_posdef++;
            /* DE-DUPLICATE ON INSERTION, AND ABORT RATHER THAN TRUNCATE.
             * This used to be `if (nhits < MAXHITS) { ...store...; nhits++; }`
             * with de-duplication deferred to the end of the k loop, and the
             * second referee pass found the hole: the cap was applied BEFORE
             * de-duplication, so an array saturated by duplicate discoveries
             * could silently drop later DISTINCT hits and then de-duplicate
             * back under the cap -- making the verifier's `nhits < maxhits`
             * test pass while a real record had been lost.  De-duplicating
             * here means the array only ever holds distinct N, so the cap can
             * only be reached by genuinely distinct records; and if it ever
             * were, the run now DIES instead of truncating.  Silent truncation
             * is the one failure mode a completeness claim cannot survive. */
            int seen = 0;
            for (int x = 0; x < nhits; x++)
                if (big_eq(&hitN[x], &N)) { seen = 1; break; }
            if (!seen) {
                if (nhits >= MAXHITS) {
                    fprintf(stderr, "FATAL: k=%d has more than %d distinct "
                            "positive-deficiency N; refusing to truncate\n",
                            K, MAXHITS);
                    exit(4);
                }
                hitN[nhits] = N; hitD[nhits] = d; nhits++;
            }
        }
        return;
    }
    big v = a;
    for (int e = 0; e <= expo[idx]; e++) {
        recurse(idx + 1, v, shift);
        if (e < expo[idx]) {
            /* Overflow of the 256-bit accumulator would SILENTLY TRUNCATE the
             * enumeration and void the completeness claim, so it is counted and
             * reported rather than swallowed.  For k <= 125 it cannot fire:
             * every divisor is at most max_i i*C(k,i) < 0.4*2^k*sqrt(k) (ELS
             * Theorem 3), which stays under 2^256.  main() refuses to certify
             * any k where the counter is nonzero. */
            if (!big_mul_small(&v, (uint64_t)primes[idx])) { n_overflow++; return; }
        }
    }
}

int main(int argc, char **argv) {
    int kmin = argc > 1 ? atoi(argv[1]) : 2;
    int kmax = argc > 2 ? atoi(argv[2]) : 40;
    int require_2k = 1;
    for (int i = 3; i < argc; i++) {
        if (!strcmp(argv[i], "--all-n")) { require_2k = 0; continue; }
        if (!strcmp(argv[i], "--min-n-2k")) { require_2k = 1; continue; }
        /* An unrecognised option used to be ignored silently, so a typo'd
         * `--alln` produced a min-n-2k run that looked like an all-n one. */
        fprintf(stderr, "FATAL: unknown option '%s'\n", argv[i]);
        return 2;
    }

    /* RANGE GUARD.  sieve() writes into a fixed primes[MAXP] with no bound
     * check of its own; with MAXP = 64 the first out-of-bounds write happens
     * when the 65th prime enters, i.e. at k = 313.  (The second referee pass
     * corrected our own figure of 293 here: pi(293) = 62.)  The certified
     * range is k <= 253 anyway -- above that max_i D_i exceeds 2^256 -- so
     * refuse rather than run into either wall. */
    if (kmin < 2 || kmax < kmin) {
        fprintf(stderr, "FATAL: bad range %d..%d\n", kmin, kmax);
        return 2;
    }
    if (kmax > MAXK) {
        fprintf(stderr, "FATAL: kmax=%d exceeds MAXK=%d; primes[%d] would "
                "overflow at k=313 and max_i D_i exceeds 2^256 above k=253\n",
                kmax, MAXK, MAXP);
        return 2;
    }

    /* PROVENANCE.  Read this before reading the PROV line as authentication,
     * because it is not authentication.
     *
     * src_sha256 is a compile-time -D string: the build asserts which source
     * it came from.  Nothing in a binary can force that assertion to be true
     * -- a modified source can be compiled with the clean hash passed in.
     *
     * exe_sha256 is computed HERE, at run time, over this process's own
     * executable image.  That is strictly more than the source assertion and
     * still strictly less than authentication: a modified binary can be built
     * to print any string it likes.  What it buys is a BINDING -- every shard
     * of a certificate names one executable image, so shards from different
     * binaries cannot be silently combined, and a third party who rebuilds
     * from the named source can compare their own hash against it.
     *
     * The guarantee that the emitted rows are right does NOT rest on any of
     * this.  It rests on the independent re-enumeration (ledger section 12),
     * which reproduced the whole row set from separately written code.  The
     * provenance line is a convenience for tracing which run produced which
     * file; it is not evidence, and no text anywhere may present it as such. */
    char exe_sha[65] = "unavailable";
    char exe_path[4096] = {0};
#ifdef __APPLE__
    uint32_t psz = sizeof exe_path;
    if (_NSGetExecutablePath(exe_path, &psz) == 0) sha256_file(exe_path, exe_sha);
#else
    ssize_t plen = readlink("/proc/self/exe", exe_path, sizeof exe_path - 1);
    if (plen > 0) { exe_path[plen] = 0; sha256_file(exe_path, exe_sha); }
#endif

    printf("PROV mode=%s src_sha256=%s exe_sha256=%s arch=%s kmin=%d kmax=%d argv=",
           require_2k ? "min-n-2k" : "all-n", SRC_SHA256, exe_sha, ARCH,
           kmin, kmax);
    for (int i = 0; i < argc; i++) printf("%s%s", i ? " " : "", argv[i]);
    printf("\n");
    printf("PROVCC %s\n", COMPILER_ID);
    printf("PROVBUILD %s\n", BUILD_CMD);
    fflush(stdout);

    for (int k = kmin; k <= kmax; k++) {
        K = k;
        sieve(k);
        for (int t = 0; t < nprimes; t++) {
            int p = primes[t], v = 0;
            long long q = p;
            while (q <= k) { v++; if (q > k / p) break; q *= p; }
            cap[t] = v;
        }
        n_candidates = n_good = n_posdef = n_overflow = 0;
        n_leaves = 0; cert_sigma = 0; cert_maxdiv = big_small(0);
        nhits = 0;

        for (int i = 1; i <= k; i++) {
            /* v_p(i*C(k,i)) = v_p(i) + v_p(k!) - v_p(i!) - v_p((k-i)!), capped */
            for (int t = 0; t < nprimes; t++) {
                int p = primes[t];
                int vi = 0, ii = i;
                while (ii % p == 0) { ii /= p; vi++; }
                int v = vi + vp_fact(k, p) - vp_fact(i, p) - vp_fact(k - i, p);
                expo[t] = v < cap[t] ? v : cap[t];
            }
            /* N = a + (k-i) and N >= 2k  =>  a >= k+i */
            MINA = require_2k ? (uint64_t)(k + i) : (uint64_t)1;
            recurse(0, big_small(1), k - i);
        }

        /* hits are de-duplicated on insertion (see recurse), so nothing to do
         * here; the old O(n^2) sweep is gone with the truncation hole it hid */
        /* sort by N */
        for (int x = 1; x < nhits; x++) {
            big kn = hitN[x]; int kd = hitD[x]; int y = x - 1;
            while (y >= 0 && big_gt(&hitN[y], &kn)) { hitN[y + 1] = hitN[y]; hitD[y + 1] = hitD[y]; y--; }
            hitN[y + 1] = kn; hitD[y + 1] = kd;
        }

        char buf[96]   /* 78 digits for 2^256, + sign + NUL; buf[64] overflowed above ~2^209 */;
        printf("k=%d candidates=%lld good=%lld posdef_hits=%d overflow=%lld %s\n",
               k, n_candidates, n_good, nhits, n_overflow,
               n_overflow ? "INCOMPLETE" : "COMPLETE");
        if (n_overflow)
            fprintf(stderr, "k=%d: %lld divisors exceeded 2^256 -- enumeration "
                    "at this k is INCOMPLETE, do not report it\n", k, n_overflow);
        print_big(buf, cert_maxdiv);
        /* nposdef counts every positive-deficiency find WITH multiplicity (the
         * same N is reachable from several i); nhits is after de-duplication;
         * maxhits is the buffer cap.  A verifier can therefore check that the
         * emitted RESULT rows number exactly nhits, and that nhits never came
         * near the cap -- i.e. that no hit was silently dropped. */
        printf("CERT k=%d ndiv=%lld sigma=%llu maxdiv=%s nposdef=%lld nhits=%d maxhits=%d\n",
               k, n_leaves, (unsigned long long)cert_sigma, buf,
               n_posdef, nhits, MAXHITS);
        for (int x = 0; x < nhits; x++) {
            print_big(buf, hitN[x]);
            printf("  RESULT k=%d N=%s d=%d\n", k, buf, hitD[x]);
        }
        fflush(stdout);
    }
    return 0;
}
