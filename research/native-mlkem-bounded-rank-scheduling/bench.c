#define _POSIX_C_SOURCE 200809L
#include <openssl/evp.h>
#include <openssl/err.h>
#include <openssl/core_names.h>
#include <openssl/params.h>
#include <openssl/crypto.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#include <stdint.h>

#define PKMAX 1600
#define CTMAX 1600
#define TRIALS 13
#define OPS 8192
#define NKEYS 64

#define CHECK(x) do { if (!(x)) { fprintf(stderr, "%s:%d %s\n",__FILE__,__LINE__,#x); ERR_print_errors_fp(stderr); exit(2); } } while (0)
typedef struct {
    EVP_PKEY *priv,*warm;
    unsigned char raw[PKMAX];
    size_t rawlen;
} key;
typedef struct {
    unsigned char ct[CTMAX], ss[32];
    size_t ctlen, sslen;
} out;
static volatile unsigned int observed;
static uint64_t ns(void) {
    struct timespec t;
    CHECK(clock_gettime(CLOCK_MONOTONIC, &t)==0);
    return (uint64_t)t.tv_sec*1000000000ULL + (uint64_t)t.tv_nsec;
}
static EVP_PKEY *public(const char *alg, const key *k) {
    EVP_PKEY *z=EVP_PKEY_new_raw_public_key_ex(NULL,alg,NULL,k->raw,k->rawlen);
    CHECK(z!=NULL);
    return z;
}
static void enc(EVP_PKEY *k, const unsigned char *seed, out *z) {
    EVP_PKEY_CTX *c=EVP_PKEY_CTX_new_from_pkey(NULL,k,NULL);
    OSSL_PARAM p[2];
    CHECK(c!=NULL);
    if (seed!=NULL) {
        p[0]=OSSL_PARAM_construct_octet_string(OSSL_KEM_PARAM_IKME,(void*)seed,32);
        p[1]=OSSL_PARAM_construct_end();
    }
    CHECK(EVP_PKEY_encapsulate_init(c,seed!=NULL?p:NULL)>0);
    z->ctlen=sizeof(z->ct); z->sslen=sizeof(z->ss);
    CHECK(EVP_PKEY_encapsulate(c,z->ct,&z->ctlen,z->ss,&z->sslen)>0);
    CHECK(z->sslen==32);
    observed ^= z->ct[0];
    EVP_PKEY_CTX_free(c);
}
static void dec(EVP_PKEY *k,const out *z) {
    unsigned char ss[32];
    size_t l=sizeof(ss);
    EVP_PKEY_CTX *c=EVP_PKEY_CTX_new_from_pkey(NULL,k,NULL);
    CHECK(c!=NULL);
    CHECK(EVP_PKEY_decapsulate_init(c,NULL)>0);
    CHECK(EVP_PKEY_decapsulate(c,ss,&l,z->ct,z->ctlen)>0);
    CHECK(l==32 && CRYPTO_memcmp(ss,z->ss,32)==0);
    OPENSSL_cleanse(ss,sizeof(ss));
    EVP_PKEY_CTX_free(c);
}
static double run(const char *alg,key *keys,int mode,int stride) {
    uint64_t start = ns();
    if (mode==4) {
        /* Fixture IDs are already mapped to canonical validated public bytes;
         * account for bucketing here, not canonical-key registry lookup. */
        size_t count[NKEYS]={0};
        for (size_t i=0;i<OPS;i++) count[(i*41u)%NKEYS]++;
        for (size_t id=0;id<NKEYS;id++) if (count[id]) {
            EVP_PKEY *p=public(alg,&keys[id]);
            for (size_t i=0;i<count[id];i++) {
                out z;
                enc(p,NULL,&z);
                OPENSSL_cleanse(z.ss,sizeof(z.ss));
            }
            EVP_PKEY_free(p);
        }
        return (double)(ns()-start)/OPS;
    }
    for (size_t i=0;i<OPS;i++) {
        key *k=&keys[(i*41u)%NKEYS];
        int use_warm=(mode==1)||(mode==3&&i%(unsigned)stride!=0);
        EVP_PKEY *p=use_warm?k->warm:public(alg,k);
        if (mode!=2) {
            out z;
            enc(p,NULL,&z);
            OPENSSL_cleanse(z.ss,sizeof(z.ss));
        }
        if (!use_warm) EVP_PKEY_free(p);
    }
    return (double)(ns()-start)/OPS;
}
static int cmp(const void *a,const void *b) {
    double x=*(const double*)a,y=*(const double*)b;
    return (x>y)-(x<y);
}
static void stat(double a[TRIALS]) {
    qsort(a,TRIALS,sizeof(double),cmp);
    printf("%.1f [%.1f, %.1f]",a[TRIALS/2],a[1],a[TRIALS-2]);
}
int main(void) {
    const char *algs[]={"ML-KEM-512","ML-KEM-768","ML-KEM-1024"};
    const size_t lengths[]={768,1088,1568};
    printf("OpenSSL %s; trials=%d ops/trial=%d fixture_keys=%d; median [2nd,12th] ns/op\n",
            OpenSSL_version(OPENSSL_VERSION),TRIALS,OPS,NKEYS);
    for (int j=0;j<3;j++) {
        const char *alg=algs[j];
        key keys[NKEYS];
        for (size_t i=0;i<NKEYS;i++) {
            keys[i].priv=EVP_PKEY_Q_keygen(NULL,NULL,alg);
            CHECK(keys[i].priv!=NULL);
            keys[i].rawlen=sizeof(keys[i].raw);
            CHECK(EVP_PKEY_get_raw_public_key(keys[i].priv,keys[i].raw,&keys[i].rawlen)>0);
            keys[i].warm=public(alg,&keys[i]);
            unsigned char heat[PKMAX];
            size_t l=sizeof(heat);
            CHECK(EVP_PKEY_get_raw_public_key(keys[i].warm,heat,&l)>0);
            CHECK(l==keys[i].rawlen && memcmp(heat,keys[i].raw,l)==0);
        }
        for (size_t i=0;i<256;i++) {
            unsigned char coins[32]={0};
            out a,b;
            EVP_PKEY *p=public(alg,&keys[i%NKEYS]);
            coins[0]=(unsigned char)i; coins[21]=(unsigned char)(7*i+9);
            enc(p,coins,&a);
            enc(keys[i%NKEYS].warm,coins,&b);
            CHECK(a.ctlen==lengths[j] && b.ctlen==a.ctlen
                    && memcmp(a.ct,b.ct,a.ctlen)==0
                    && CRYPTO_memcmp(a.ss,b.ss,32)==0);
            dec(keys[i%NKEYS].priv,&a);
            enc(keys[i%NKEYS].warm,NULL,&b);
            dec(keys[i%NKEYS].priv,&b);
            OPENSSL_cleanse(a.ss,sizeof(a.ss)); OPENSSL_cleanse(b.ss,sizeof(b.ss));
            EVP_PKEY_free(p);
        }
        double a[6][TRIALS];
        for (int t=0;t<TRIALS;t++) {
            for (int s=0;s<6;s++) {
                int m=(t+s)%6;
                a[m][t]=run(alg,keys,m==5?4:m>=3?3:m,m==3?2:10);
            }
        }
        printf("%s correctness=256 exact deterministic output pairs + 512 decap matches\n",alg);
        const char *labels[]={"cold import+enc","warm enc","import only","50% hits","90% hits","batch 1 handle"};
        for (int m=0;m<6;m++) {
            printf("  %-15s ",labels[m]); stat(a[m]); puts("");
        }
        for (size_t i=0;i<NKEYS;i++) {
            EVP_PKEY_free(keys[i].priv); EVP_PKEY_free(keys[i].warm);
        }
    }
}
