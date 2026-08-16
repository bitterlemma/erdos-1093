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
 * number i*C(k,i) is never formed.  Arithmetic is unsigned __int128, which
 * bounds usable k at 125.  THIS FILE replaces it with a 256-bit type, moving
 * that ceiling to k ~ 250 (max a_i ~ 0.4 * 2^k * sqrt(k), ELS Theorem 3), so
 * that the limit on k becomes compute rather than word size.
 *
 * Build:  cc -O3 -march=native -o enumerate256 enumerate256.c
 * Usage:  ./enumerate256 <kmin> <kmax> [--min-n-2k|--all-n]
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

/* ---- 256-bit unsigned, little-endian 4x64 -----------------------------
 * Replaces unsigned __int128 so that k is limited by COMPUTE rather than by
 * arithmetic width.  Every operand here is either a big or a small scalar
 * (a prime <= k, or k+i), so only mul/div/mod/add/cmp by a small suffice.
 * This file must reproduce enumerate.c exactly on its whole valid range;
 * that agreement is the check on this arithmetic.       */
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
static long long n_overflow;  /* divisors skipped because they exceed 2^128 */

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
        if (big_lt_small(&a, MINA)) return;
        n_candidates++;
        big N = a;
        big_add_small(&N, (uint64_t)shift);
        if (!is_good(&N, K)) return;
        n_good++;
        int d = deficiency(&N, K);
        if (d >= 1) {
            n_posdef++;
            if (nhits < MAXHITS) { hitN[nhits] = N; hitD[nhits] = d; nhits++; }
        }
        return;
    }
    big v = a;
    for (int e = 0; e <= expo[idx]; e++) {
        recurse(idx + 1, v, shift);
        if (e < expo[idx]) {
            /* Overflow of the 128-bit accumulator would SILENTLY TRUNCATE the
             * enumeration and void the completeness claim, so it is counted and
             * reported rather than swallowed.  For k <= 125 it cannot fire:
             * every divisor is at most max_i i*C(k,i) < 0.4*2^k*sqrt(k) (ELS
             * Theorem 3), which stays under 2^128.  main() refuses to certify
             * any k where the counter is nonzero. */
            if (!big_mul_small(&v, (uint64_t)primes[idx])) { n_overflow++; return; }
        }
    }
}

int main(int argc, char **argv) {
    int kmin = argc > 1 ? atoi(argv[1]) : 2;
    int kmax = argc > 2 ? atoi(argv[2]) : 40;
    int require_2k = 1;
    for (int i = 3; i < argc; i++) if (!strcmp(argv[i], "--all-n")) require_2k = 0;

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

        /* de-duplicate hits (the same N can be reached from several i) */
        for (int x = 0; x < nhits; x++)
            for (int y = x + 1; y < nhits; y++)
                if (big_eq(&hitN[y], &hitN[x])) { hitN[y] = hitN[--nhits]; hitD[y] = hitD[nhits]; y--; }
        /* sort by N */
        for (int x = 1; x < nhits; x++) {
            big kn = hitN[x]; int kd = hitD[x]; int y = x - 1;
            while (y >= 0 && big_gt(&hitN[y], &kn)) { hitN[y + 1] = hitN[y]; hitD[y + 1] = hitD[y]; y--; }
            hitN[y + 1] = kn; hitD[y + 1] = kd;
        }

        char buf[64];
        printf("k=%d candidates=%lld good=%lld posdef_hits=%d overflow=%lld %s\n",
               k, n_candidates, n_good, nhits, n_overflow,
               n_overflow ? "INCOMPLETE" : "COMPLETE");
        if (n_overflow)
            fprintf(stderr, "k=%d: %lld divisors exceeded 2^128 -- enumeration "
                    "at this k is INCOMPLETE, do not report it\n", k, n_overflow);
        for (int x = 0; x < nhits; x++) {
            print_big(buf, hitN[x]);
            printf("  RESULT k=%d N=%s d=%d\n", k, buf, hitD[x]);
        }
        fflush(stdout);
    }
    return 0;
}
