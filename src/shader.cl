#define __INJECTS__
#ifdef __INJECTS__
#define CHUNK (0)
#define FILTER(h) (false)
#define FUTURE_MODE (0)
#endif

#define F0(b, c, d) bitselect((d), (c), (b))
#define F1(b, c, d) ((b) ^ (c) ^ (d))
#define F2(b, c, d) (((b) & (c)) | (((b) | (c)) & (d)))

#define SHA1_STEP(a, b, c, d, e, w_val, f_expr, k_val) \
    do { \
        (e) += rotate((a), 5u) + (f_expr) + (k_val) + (w_val); \
        (b) = rotate((b), 30u); \
    } while (0)

#define SHA1_R5(F, K, X0, X1, X2, X3, X4) \
    SHA1_STEP(a, b, c, d, e, X0, F(b, c, d), K); \
    SHA1_STEP(e, a, b, c, d, X1, F(a, b, c), K); \
    SHA1_STEP(d, e, a, b, c, X2, F(e, a, b), K); \
    SHA1_STEP(c, d, e, a, b, X3, F(d, e, a), K); \
    SHA1_STEP(b, c, d, e, a, X4, F(c, d, e), K)

#define EXP0  (w0  = rotate(w13 ^ w8  ^ w2  ^ w0,  1u))
#define EXP1  (w1  = rotate(w14 ^ w9  ^ w3  ^ w1,  1u))
#define EXP2  (w2  = rotate(w15 ^ w10 ^ w4  ^ w2,  1u))
#define EXP3  (w3  = rotate(w0  ^ w11 ^ w5  ^ w3,  1u))
#define EXP4  (w4  = rotate(w1  ^ w12 ^ w6  ^ w4,  1u))
#define EXP5  (w5  = rotate(w2  ^ w13 ^ w7  ^ w5,  1u))
#define EXP6  (w6  = rotate(w3  ^ w14 ^ w8  ^ w6,  1u))
#define EXP7  (w7  = rotate(w4  ^ w15 ^ w9  ^ w7,  1u))
#define EXP8  (w8  = rotate(w5  ^ w0  ^ w10 ^ w8,  1u))
#define EXP9  (w9  = rotate(w6  ^ w1  ^ w11 ^ w9,  1u))
#define EXP10 (w10 = rotate(w7  ^ w2  ^ w12 ^ w10, 1u))
#define EXP11 (w11 = rotate(w8  ^ w3  ^ w13 ^ w11, 1u))
#define EXP12 (w12 = rotate(w9  ^ w4  ^ w14 ^ w12, 1u))
#define EXP13 (w13 = rotate(w10 ^ w5  ^ w15 ^ w13, 1u))
#define EXP14 (w14 = rotate(w11 ^ w6  ^ w0  ^ w14, 1u))
#define EXP15 (w15 = rotate(w12 ^ w7  ^ w1  ^ w15, 1u))

#define SHA1_ROUNDS_5_TO_79() \
    SHA1_R5(F0, 0x5A827999u, w5,    w6,    w7,    w8,    w9); \
    SHA1_R5(F0, 0x5A827999u, w10,   w11,   w12,   w13,   w14); \
    SHA1_R5(F0, 0x5A827999u, w15,   EXP0,  EXP1,  EXP2,  EXP3); \
    SHA1_R5(F1, 0x6ED9EBA1u, EXP4,  EXP5,  EXP6,  EXP7,  EXP8); \
    SHA1_R5(F1, 0x6ED9EBA1u, EXP9,  EXP10, EXP11, EXP12, EXP13); \
    SHA1_R5(F1, 0x6ED9EBA1u, EXP14, EXP15, EXP0,  EXP1,  EXP2); \
    SHA1_R5(F1, 0x6ED9EBA1u, EXP3,  EXP4,  EXP5,  EXP6,  EXP7); \
    SHA1_R5(F2, 0x8F1BBCDCu, EXP8,  EXP9,  EXP10, EXP11, EXP12); \
    SHA1_R5(F2, 0x8F1BBCDCu, EXP13, EXP14, EXP15, EXP0,  EXP1); \
    SHA1_R5(F2, 0x8F1BBCDCu, EXP2,  EXP3,  EXP4,  EXP5,  EXP6); \
    SHA1_R5(F2, 0x8F1BBCDCu, EXP7,  EXP8,  EXP9,  EXP10, EXP11); \
    SHA1_R5(F1, 0xCA62C1D6u, EXP12, EXP13, EXP14, EXP15, EXP0); \
    SHA1_R5(F1, 0xCA62C1D6u, EXP1,  EXP2,  EXP3,  EXP4,  EXP5); \
    SHA1_R5(F1, 0xCA62C1D6u, EXP6,  EXP7,  EXP8,  EXP9,  EXP10); \
    SHA1_R5(F1, 0xCA62C1D6u, EXP11, EXP12, EXP13, EXP14, EXP15)

__kernel void vanity_sha1(__constant uint *hashdata, __global uint *result, const ulong iter, const uint max_time_range) {
    uint gid = get_global_id(0);
    uint gsize = get_global_size(0);
    uint nonce = hashdata[1];

#if FUTURE_MODE
    uint max_offset = 0xFFFFFFFFu - nonce;
    uint ts = nonce + gid;
#else
    uint max_offset = nonce;
    uint ts = nonce - gid;
#endif
    if (max_time_range && max_time_range < max_offset) {
        max_offset = max_time_range;
    }

    uint my_iters = 0;
    if (gid <= max_offset) {
        ulong avail = (ulong)(max_offset - gid) / (ulong)gsize + 1ul;
        my_iters = (avail < iter) ? (uint)avail : (uint)iter;
    }

#if CHUNK == 1
    uint w0_c  = hashdata[0];
    uint w2_c  = hashdata[2];
    uint w3_c  = hashdata[3];
    uint w4_c  = hashdata[4];
    uint w5_c  = hashdata[5];
    uint w6_c  = hashdata[6];
    uint w7_c  = hashdata[7];
    uint w8_c  = hashdata[8];
    uint w9_c  = hashdata[9];
    uint w10_c = hashdata[10];
    uint w11_c = hashdata[11];
    uint w12_c = hashdata[12];
    uint w13_c = hashdata[13];
    uint w14_c = hashdata[14];
    uint w15_c = hashdata[15];

    uint p_a = 0x67452301u;
    uint p_b = 0xEFCDAB89u;
    uint p_c = 0x98BADCFEu;
    uint p_d = 0x10325476u;
    uint p_e = 0xC3D2E1F0u;
    SHA1_STEP(p_a, p_b, p_c, p_d, p_e, w0_c, F0(p_b, p_c, p_d), 0x5A827999u);

    for (uint i = 0; i < my_iters; i++) {
        uint w0  = w0_c;
        uint w1  = ts;
        uint w2  = w2_c;
        uint w3  = w3_c;
        uint w4  = w4_c;
        uint w5  = w5_c;
        uint w6  = w6_c;
        uint w7  = w7_c;
        uint w8  = w8_c;
        uint w9  = w9_c;
        uint w10 = w10_c;
        uint w11 = w11_c;
        uint w12 = w12_c;
        uint w13 = w13_c;
        uint w14 = w14_c;
        uint w15 = w15_c;

        uint a = p_a;
        uint b = p_b;
        uint c = p_c;
        uint d = p_d;
        uint e = p_e;

        SHA1_STEP(e, a, b, c, d, w1, F0(a, b, c), 0x5A827999u);
        SHA1_STEP(d, e, a, b, c, w2, F0(e, a, b), 0x5A827999u);
        SHA1_STEP(c, d, e, a, b, w3, F0(d, e, a), 0x5A827999u);
        SHA1_STEP(b, c, d, e, a, w4, F0(c, d, e), 0x5A827999u);
        SHA1_ROUNDS_5_TO_79();

        uint h[5] = {
            0x67452301u + a,
            0xEFCDAB89u + b,
            0x98BADCFEu + c,
            0x10325476u + d,
            0xC3D2E1F0u + e
        };

        if (FILTER(h)) {
            *result = ts;
            break;
        }

#if FUTURE_MODE
        ts += gsize;
#else
        ts -= gsize;
#endif
    }
#else
    for (uint i = 0; i < my_iters; i++) {
        uint h[5] = {0x67452301u, 0xEFCDAB89u, 0x98BADCFEu, 0x10325476u, 0xC3D2E1F0u};

        #pragma unroll
        for (uint chunk = 0; chunk < CHUNK; chunk++) {
            uint base = chunk * 16;
            uint w0  = hashdata[base + 0];
            uint w1  = (chunk == 0) ? ts : hashdata[base + 1];
            uint w2  = hashdata[base + 2];
            uint w3  = hashdata[base + 3];
            uint w4  = hashdata[base + 4];
            uint w5  = hashdata[base + 5];
            uint w6  = hashdata[base + 6];
            uint w7  = hashdata[base + 7];
            uint w8  = hashdata[base + 8];
            uint w9  = hashdata[base + 9];
            uint w10 = hashdata[base + 10];
            uint w11 = hashdata[base + 11];
            uint w12 = hashdata[base + 12];
            uint w13 = hashdata[base + 13];
            uint w14 = hashdata[base + 14];
            uint w15 = hashdata[base + 15];

            uint a = h[0];
            uint b = h[1];
            uint c = h[2];
            uint d = h[3];
            uint e = h[4];

            SHA1_R5(F0, 0x5A827999u, w0, w1, w2, w3, w4);
            SHA1_ROUNDS_5_TO_79();

            h[0] += a;
            h[1] += b;
            h[2] += c;
            h[3] += d;
            h[4] += e;
        }

        if (FILTER(h)) {
            *result = ts;
            break;
        }

#if FUTURE_MODE
        ts += gsize;
#else
        ts -= gsize;
#endif
    }
#endif
}
