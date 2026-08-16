/* indep.c -- independent re-enumeration of good binomial coefficients with
 * positive deficiency, for Erdos problem #1093.
 *
 * Written from the mathematical definition alone.  Shares no code with
 * the primary enumerate*.c or certificate*.py (none of which were read
 * by the author of this file).
 *
 * DEFINITIONS USED
 *   C(N,k) is *good*            <=>  no prime p <= k divides C(N,k).
 *   d(N,k) (the deficiency)     :=   #{ j in [1,k] : N-k+j is k-smooth },
 *                                    where m is k-smooth iff every prime
 *                                    factor of m is <= k (so m = 1 is smooth).
 *
 * SEARCH SPACE (derived, not assumed -- see the derivation in the forum post)
 *   Write N-k+j = a_j b_j with a_j the k-smooth part.  If d(N,k) >= 1 then
 *   b_j = 1 for some j, i.e. N-k+j = a_j.  ELS93 Lemma 2 says that if C(N,k)
 *   is good then a_j | j*C(k,j).  Hence every N with a good C(N,k) and
 *   d(N,k) >= 1 has the shape
 *        N = a + (k-j),   a | D_j := j*C(k,j),   1 <= j <= k.
 *   Note j*C(k,j) is k-smooth (all its prime factors are <= k), so every
 *   candidate automatically has d >= 1; the only filter needed is goodness.
 *   No cap on prime powers is applied here (the "CAP" refinement of the
 *   notes are NOT used), so this enumeration is complete relative to Lemma 2
 *   alone.  For information, cap violations are counted and reported.
 *   No lower bound on N is imposed: Lucas' criterion rejects N < k by itself.
 *
 * GOODNESS TEST (stated explicitly, as required):
 *   Lucas/Kummer digit domination.  p does not divide C(N,k) iff every
 *   base-p digit of k is <= the corresponding digit of N.  Since k < p^m for
 *   the least such m, this depends only on N mod p^m, so it is a table lookup
 *   on a precomputed byte array of size p^m.
 *
 * DEFICIENCY: own trial division by every prime <= k on a 256-bit integer.
 *
 * GMP is used only outside the hot loop: to form the exact integer j*C(k,j),
 * to factor it, to compute tau(D_j) (an independent predictor of the DFS leaf
 * count), and to bound D_j for the overflow gate.
 */

#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <pthread.h>
#include <gmp.h>

#define NL 4                 /* 256-bit accumulator */
#define MAXPRIMES 64

typedef struct { uint64_t w[NL]; } u256;

static inline void u_set_ui(u256 *a, uint64_t v){ a->w[0]=v; a->w[1]=a->w[2]=a->w[3]=0; }

/* r = a*m ; returns 1 if the product does not fit in 256 bits */
static inline int u_mul_small(u256 *r, const u256 *a, uint64_t m){
    unsigned __int128 c = 0;
    for (int j = 0; j < NL; j++){
        c += (unsigned __int128)a->w[j] * m;
        r->w[j] = (uint64_t)c;
        c >>= 64;
    }
    return c != 0;
}
/* r = a+m */
static inline int u_add_small(u256 *r, const u256 *a, uint64_t m){
    unsigned __int128 c = m;
    for (int j = 0; j < NL; j++){
        c += a->w[j];
        r->w[j] = (uint64_t)c;
        c >>= 64;
    }
    return c != 0;
}
/* r = a-m ; returns 1 on borrow out (underflow).  m < 2^32 in all uses. */
static inline int u_sub_small(u256 *r, const u256 *a, uint64_t m){
    uint64_t borrow = m;
    for (int j = 0; j < NL; j++){
        uint64_t x = a->w[j];
        r->w[j] = x - borrow;
        uint64_t nb = (x < borrow) ? 1 : 0;
        borrow = nb;
        if (!borrow){ for (int t = j+1; t < NL; t++) r->w[t] = a->w[t]; return 0; }
    }
    return (int)borrow;
}
static inline int u_is_one(const u256 *a){ return a->w[0]==1 && a->w[1]==0 && a->w[2]==0 && a->w[3]==0; }
static inline int u_is_zero(const u256 *a){ return (a->w[0]|a->w[1]|a->w[2]|a->w[3])==0; }

/* q = a/d, return a mod d  (d < 2^32) */
static inline uint64_t u_divmod_small(u256 *q, const u256 *a, uint64_t d){
    unsigned __int128 r = 0;
    for (int j = NL-1; j >= 0; j--){
        r = (r << 64) | a->w[j];
        q->w[j] = (uint64_t)(r / d);
        r %= d;
    }
    return (uint64_t)r;
}
static inline uint64_t u_mod_small(const u256 *a, uint64_t d){
    unsigned __int128 r = 0;
    for (int j = NL-1; j >= 0; j--){
        r = ((r << 64) | a->w[j]) % d;
    }
    return (uint64_t)r;
}
static void u_to_str(const u256 *a, char *out){       /* decimal, out >= 80 bytes */
    char tmp[80]; int n = 0; u256 v = *a, q;
    if (u_is_zero(&v)) { out[0]='0'; out[1]=0; return; }
    while (!u_is_zero(&v)) { uint64_t r = u_divmod_small(&q, &v, 10); tmp[n++] = (char)('0'+r); v = q; }
    for (int j = 0; j < n; j++) out[j] = tmp[n-1-j];
    out[n] = 0;
}

/* ------------------------------------------------------------------ */
/* goodness test tables, one per prime p <= k                          */
/* ------------------------------------------------------------------ */
typedef struct {
    uint32_t p;
    uint32_t P;          /* least power of p exceeding k */
    int      pow2;       /* 1 if P is a power of two (p == 2) */
    uint32_t W[2*NL];    /* 2^(32j) mod P */
    uint8_t *ok;         /* ok[r] = 1 iff digits of r dominate digits of k */
    double   acc;        /* acceptance rate, used to order the tests */
} gtest_t;

typedef struct {
    int k;
    int nprimes;
    uint32_t primes[MAXPRIMES];
    int ng;
    gtest_t g[MAXPRIMES];     /* ordered most-selective first */
} kctx_t;

static int cmp_gtest(const void *A, const void *B){
    const gtest_t *a = A, *b = B;
    if (a->acc < b->acc) return -1;
    if (a->acc > b->acc) return 1;
    return (int)a->p - (int)b->p;
}

static void build_kctx(kctx_t *c, int k){
    c->k = k;
    c->nprimes = 0;
    for (int p = 2; p <= k; p++){
        int isp = 1;
        for (int q = 2; (long)q*q <= p; q++) if (p % q == 0) { isp = 0; break; }
        if (isp) c->primes[c->nprimes++] = (uint32_t)p;
    }
    c->ng = c->nprimes;
    for (int t = 0; t < c->nprimes; t++){
        gtest_t *g = &c->g[t];
        uint32_t p = c->primes[t];
        uint64_t P = 1; int m = 0;
        while (P <= (uint64_t)k) { P *= p; m++; }
        g->p = p; g->P = (uint32_t)P;
        g->pow2 = (p == 2);
        uint64_t w = 1;
        for (int j = 0; j < 2*NL; j++){
            g->W[j] = (uint32_t)w;
            /* w *= 2^32 mod P */
            w = (w * (uint64_t)(((uint64_t)1<<32) % P)) % P;
        }
        int kd[16];
        { uint32_t kk = (uint32_t)k; for (int j = 0; j < m; j++){ kd[j] = kk % p; kk /= p; } }
        g->ok = malloc(P);
        uint64_t nok = 0;
        for (uint32_t r = 0; r < P; r++){
            uint32_t rr = r; int good = 1;
            for (int j = 0; j < m; j++){ int d = rr % p; rr /= p; if (d < kd[j]) { good = 0; break; } }
            g->ok[r] = (uint8_t)good;
            nok += good;
        }
        g->acc = (double)nok / (double)P;
    }
    qsort(c->g, c->ng, sizeof(gtest_t), cmp_gtest);
}

static inline uint32_t nres(const u256 *n, const gtest_t *g, int nh){
    if (g->pow2) return (uint32_t)(n->w[0] & (uint64_t)(g->P - 1));
    const uint32_t *h = (const uint32_t *)n->w;   /* little-endian */
    uint64_t s = 0;
    for (int j = 0; j < nh; j++) s += (uint64_t)h[j] * (uint64_t)g->W[j];
    return (uint32_t)(s % g->P);
}
static inline int is_good(const u256 *n, const kctx_t *c, int nh){
    for (int t = 0; t < c->ng; t++)
        if (!c->g[t].ok[nres(n, &c->g[t], nh)]) return 0;
    return 1;
}

/* deficiency by own trial division */
static int deficiency(const u256 *N, const kctx_t *c){
    int k = c->k, d = 0;
    for (int j = 1; j <= k; j++){
        u256 m, q;
        if (u_sub_small(&m, N, (uint64_t)(k - j))) return -1;   /* N < k-j : impossible here */
        if (u_is_zero(&m)) continue;
        for (int t = 0; t < c->nprimes && !u_is_one(&m); t++){
            uint64_t p = c->primes[t];
            while (u_mod_small(&m, p) == 0) { u_divmod_small(&q, &m, p); m = q; }
        }
        if (u_is_one(&m)) d++;
    }
    return d;
}

/* ------------------------------------------------------------------ */
/* tasks                                                               */
/* ------------------------------------------------------------------ */
typedef struct {
    int k, i;
    int np;
    uint32_t pr[MAXPRIMES];    /* primes with positive exponent; p=2 placed last */
    int      ex[MAXPRIMES];
    uint64_t tau;              /* predicted leaf count */
    int      nh;               /* half-limbs needed */
    double   w;
} task_t;

typedef struct { u256 N; int k; int d; } hit_t;

static task_t *tasks; static int ntasks;
static kctx_t *kctx;  static int KLO, KHI;
static volatile int next_task;
static pthread_mutex_t mtx = PTHREAD_MUTEX_INITIALIZER;

static unsigned long long *cand_k, *good_k;
static hit_t *hits; static long nhits, hitcap;
static int overflow_flag = 0;
static unsigned long long leaf_mismatch = 0;

typedef struct {
    const kctx_t *c;
    const task_t *t;
    unsigned long long leaves, good;
    hit_t *loc; long nloc, loccap;
    int ovf;
} run_t;

static void emit(run_t *R, const u256 *N){
    if (R->nloc == R->loccap){
        R->loccap = R->loccap ? R->loccap*2 : 256;
        R->loc = realloc(R->loc, R->loccap * sizeof(hit_t));
    }
    R->loc[R->nloc].N = *N;
    R->loc[R->nloc].k = R->c->k;
    R->loc[R->nloc].d = deficiency(N, R->c);
    R->nloc++;
}

static void rec(run_t *R, int idx, const u256 *v){
    const task_t *t = R->t;
    uint64_t shift = (uint64_t)(t->k - t->i);
    if (idx == t->np){
        u256 N;
        R->leaves++;
        if (u_add_small(&N, v, shift)) { R->ovf = 1; return; }
        if (is_good(&N, R->c, t->nh)) { R->good++; emit(R, &N); }
        return;
    }
    if (idx == t->np - 1){
        /* innermost level: tight loop */
        u256 cur = *v, nxt, N;
        uint64_t p = t->pr[idx];
        int e = t->ex[idx];
        for (int a = 0; ; a++){
            R->leaves++;
            if (u_add_small(&N, &cur, shift)) { R->ovf = 1; return; }
            if (is_good(&N, R->c, t->nh)) { R->good++; emit(R, &N); }
            if (a == e) break;
            if (u_mul_small(&nxt, &cur, p)) { R->ovf = 1; return; }
            cur = nxt;
        }
        return;
    }
    u256 cur = *v, nxt;
    uint64_t p = t->pr[idx];
    int e = t->ex[idx];
    for (int a = 0; ; a++){
        rec(R, idx+1, &cur);
        if (a == e) break;
        if (u_mul_small(&nxt, &cur, p)) { R->ovf = 1; return; }
        cur = nxt;
    }
}

static void *worker(void *arg){
    (void)arg;
    for (;;){
        int id;
        pthread_mutex_lock(&mtx);
        id = next_task++;
        pthread_mutex_unlock(&mtx);
        if (id >= ntasks) break;
        task_t *t = &tasks[id];
        run_t R; memset(&R, 0, sizeof R);
        R.c = &kctx[t->k - KLO]; R.t = t;
        u256 one; u_set_ui(&one, 1);
        rec(&R, 0, &one);

        pthread_mutex_lock(&mtx);
        cand_k[t->k - KLO] += R.leaves;
        good_k[t->k - KLO] += R.good;
        if (R.leaves != t->tau) leaf_mismatch++;
        if (R.ovf) overflow_flag = 1;
        if (nhits + R.nloc > hitcap){
            hitcap = (nhits + R.nloc) * 2 + 1024;
            hits = realloc(hits, hitcap * sizeof(hit_t));
        }
        memcpy(hits + nhits, R.loc, R.nloc * sizeof(hit_t));
        nhits += R.nloc;
        pthread_mutex_unlock(&mtx);
        free(R.loc);
    }
    return NULL;
}

static int cmp_task(const void *A, const void *B){
    const task_t *a = A, *b = B;
    if (a->tau > b->tau) return -1;
    if (a->tau < b->tau) return 1;
    return 0;
}
static int cmp_hit(const void *A, const void *B){
    const hit_t *a = A, *b = B;
    if (a->k != b->k) return a->k - b->k;
    for (int j = NL-1; j >= 0; j--){
        if (a->N.w[j] != b->N.w[j]) return a->N.w[j] < b->N.w[j] ? -1 : 1;
    }
    return 0;
}

int main(int argc, char **argv){
    if (argc < 3){ fprintf(stderr, "usage: %s klo khi [threads]\n", argv[0]); return 2; }
    KLO = atoi(argv[1]); KHI = atoi(argv[2]);
    int nthreads = argc > 3 ? atoi(argv[3]) : 1;

    { uint64_t x = 1; if (*(uint32_t*)&x != 1){ fprintf(stderr,"big-endian host unsupported\n"); return 3; } }

    int nk = KHI - KLO + 1;
    kctx = calloc(nk, sizeof(kctx_t));
    cand_k = calloc(nk, sizeof(unsigned long long));
    good_k = calloc(nk, sizeof(unsigned long long));
    for (int k = KLO; k <= KHI; k++) build_kctx(&kctx[k-KLO], k);

    /* build tasks with GMP */
    int cap = 0; for (int k = KLO; k <= KHI; k++) cap += k;
    tasks = calloc(cap, sizeof(task_t));
    ntasks = 0;
    unsigned long long capbite = 0;
    mpz_t M, D, bin; mpz_inits(M, D, bin, NULL);
    for (int k = KLO; k <= KHI; k++){
        kctx_t *c = &kctx[k-KLO];
        for (int i = 1; i <= k; i++){
            mpz_bin_uiui(bin, (unsigned long)k, (unsigned long)i);
            mpz_mul_ui(M, bin, (unsigned long)i);            /* D_i = i*C(k,i) */
            task_t *t = &tasks[ntasks];
            t->k = k; t->i = i; t->np = 0; t->tau = 1;
            mpz_set(D, M);
            for (int s = 0; s < c->nprimes; s++){
                uint32_t p = c->primes[s];
                int e = 0;
                while (mpz_divisible_ui_p(D, p)) { mpz_divexact_ui(D, D, p); e++; }
                /* cap diagnostic: largest v with p^v <= k */
                { long pv = 1; int capv = 0; while (pv * (long)p <= (long)k) { pv *= p; capv++; }
                  if (e > capv) capbite++; }
                if (e > 0){ t->pr[t->np] = p; t->ex[t->np] = e; t->np++; t->tau *= (uint64_t)(e+1); }
            }
            if (mpz_cmp_ui(D, 1) != 0){
                gmp_fprintf(stderr, "FATAL: D_%d for k=%d has a factor > k: %Zd\n", i, k, D);
                return 4;
            }
            /* move p=2 (if present) to the innermost position */
            if (t->np > 1 && t->pr[0] == 2){
                uint32_t p0 = t->pr[0]; int e0 = t->ex[0];
                for (int s = 0; s < t->np-1; s++){ t->pr[s] = t->pr[s+1]; t->ex[s] = t->ex[s+1]; }
                t->pr[t->np-1] = p0; t->ex[t->np-1] = e0;
            }
            /* half-limbs needed for N = D_i + (k-i) */
            mpz_add_ui(D, M, (unsigned long)k);
            size_t bits = mpz_sizeinbase(D, 2);
            if (bits > 250){ fprintf(stderr, "FATAL: D_%d(k=%d) needs %zu bits\n", i, k, bits); return 5; }
            int nh = (int)((bits + 31) / 32); if (nh < 1) nh = 1; if (nh > 2*NL) nh = 2*NL;
            t->nh = nh;
            ntasks++;
        }
    }
    mpz_clears(M, D, bin, NULL);
    fprintf(stderr, "tasks=%d cap_violations=%llu threads=%d\n", ntasks, capbite, nthreads);

    unsigned long long total_pred = 0;
    for (int s = 0; s < ntasks; s++) total_pred += tasks[s].tau;
    fprintf(stderr, "predicted total candidates = %llu\n", total_pred);

    qsort(tasks, ntasks, sizeof(task_t), cmp_task);

    pthread_t *th = calloc(nthreads, sizeof(pthread_t));
    for (int s = 0; s < nthreads; s++) pthread_create(&th[s], NULL, worker, NULL);
    for (int s = 0; s < nthreads; s++) pthread_join(th[s], NULL);

    qsort(hits, nhits, sizeof(hit_t), cmp_hit);

    printf("HEADER klo=%d khi=%d cap_violations=%llu leaf_mismatch=%llu overflow=%d\n",
           KLO, KHI, capbite, leaf_mismatch, overflow_flag);
    long p = 0;
    for (int k = KLO; k <= KHI; k++){
        long q = p; int nd = 0;
        while (q < nhits && hits[q].k == k){
            if (q == p || cmp_hit(&hits[q], &hits[q-1]) != 0) nd++;
            q++;
        }
        printf("K k=%d candidates=%llu good=%llu distinct_hits=%d %s\n",
               k, cand_k[k-KLO], good_k[k-KLO], nd, overflow_flag ? "INCOMPLETE" : "COMPLETE");
        char buf[80];
        for (long r = p; r < q; r++){
            if (r > p && cmp_hit(&hits[r], &hits[r-1]) == 0) continue;
            u_to_str(&hits[r].N, buf);
            printf("RESULT k=%d N=%s d=%d\n", k, buf, hits[r].d);
        }
        p = q;
    }
    fflush(stdout);
    return 0;
}
