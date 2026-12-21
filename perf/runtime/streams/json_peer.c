// Matched JSON parser. Validated tokens are decoded only in mode 1.
#include <stdint.h>
#include <stdbool.h>
#include <string.h>

enum { CAP = 2097152 };
#define BAD(i) (0x80000000u | (i))
#define FULL UINT32_MAX
typedef uint32_t U;
typedef uint8_t B;

static U space(const B *x, U p, U n) {
    while (p < n && (x[p] == ' ' || x[p] == '\t' || x[p] == '\r' || x[p] == '\n')) p++;
    return p;
}

static U hex4(const B *x, U p, U n) {
    if (p > n || n - p < 4) return FULL;
    U v = 0;
    for (U i = 0; i < 4; i++) {
        U c = x[p+i], d = c - '0';
        if (d > 9) {
            d = (c | 32) - 'a';
            if (d > 5) return FULL;
            d += 10;
        }
        v = v * 16 + d;
    }
    return v;
}

static U unicode(const B *x, U *p, U n) {
    U h = hex4(x,*p,n);
    if (h == FULL || (h >= 0xdc00 && h <= 0xdfff)) return FULL;
    *p += 4;
    if (h < 0xd800 || h > 0xdbff) return h;
    if (n - *p < 6 || x[*p] != '\\' || x[*p+1] != 'u') return FULL;
    U l = hex4(x,*p+2,n);
    if (l < 0xdc00 || l > 0xdfff) return FULL;
    *p += 6;
    return 0x10000 + ((h - 0xd800) << 10) + l - 0xdc00;
}

static inline bool plain(uint64_t w) {
    uint64_t controls = w - 0x2020202020202020ULL;
    uint64_t quotes = (w ^ 0x2222222222222222ULL) - 0x0101010101010101ULL;
    uint64_t escapes = (w ^ 0x5c5c5c5c5c5c5c5cULL) - 0x0101010101010101ULL;
    return !((w | controls | quotes | escapes) & 0x8080808080808080ULL);
}

#ifdef ASM_SCAN
extern U plain_run(const B *, U, U);
#else
static inline U plain_run(const B *x, U p, U n) {
    while (p + 8 <= n) {
        uint64_t w;
        memcpy(&w,x+p,8);
        if (!plain(w)) break;
        p += 8;
    }
    return p;
}
#endif

static U quoted(const B *x, U p, U n) {
    p++;
    while (p < n) {
        p = plain_run(x,p,n);
        if (p == n) break;
        U c = x[p++];
        if (c == '"') return p;
        if (c < 32) break;
        if (c == '\\') {
            if (p == n) break;
            U e = x[p++];
            if (e == 'u') {
                if (unicode(x,&p,n) == FULL) break;
            } else if (e != '"' && e != '/' && e != '\\' && e != 'b' &&
                       e != 'f' && e != 'n' && e != 'r' && e != 't') break;
        } else if (c >= 128) {
            if (c < 194 || c > 244 || p == n) break;
            U b = x[p], k = 1 + (c >= 224) + (c >= 240);
            if ((c == 224 && b < 160) || (c == 237 && b >= 160) ||
                (c == 240 && b < 144) || (c == 244 && b >= 144) || k > n-p) break;
            while (k--) if ((x[p++] & 192) != 128) return 0;
        }
    }
    return 0;
}

static U digits(const B *x, U p, U n) {
    U start = p;
    while (p < n && x[p] >= '0' && x[p] <= '9') p++;
    return p == start ? 0 : p;
}

static U number(const B *x, U p, U n) {
    if (x[p] == '-') p++;
    if (p < n && x[p] == '0') p++;
    else if (!(p = digits(x,p,n))) return 0;
    if (p < n && x[p] == '.' && !(p = digits(x,p+1,n))) return 0;
    if (p < n && (x[p] | 32) == 'e') {
        p++;
        if (p < n && (x[p] == '-' || x[p] == '+')) p++;
        p = digits(x,p,n);
    }
    return p;
}

static void put24(B *y, U v) {
    y[0] = v; y[1] = v >> 8; y[2] = v >> 16;
}

static U decimal(const B *x, U start, U end, B *y, U out, U limit) {
    if (out + 13 > limit) return FULL;
    bool sign = x[start] == '-', point = false;
    U p = start + sign, count = 0, frac = 0, e = 0;
    uint64_t m = 0;
    while (p < end) {
        U c = x[p++];
        if ((c | 32) == 'e') break;
        if (c == '.') { point = true; continue; }
        if (++count > 19) return BAD(start);
        frac += point;
        m = m * 10 + (c - '0');
    }
    if (p < end) {
        bool neg = x[p] == '-';
        if (neg || x[p] == '+') p++;
        if (end - p > 6) return BAD(start);
        while (p < end) e = e * 10 + x[p++] - '0';
        if (neg) e = 0u - e;
    }
    e -= frac;
    y[out++] = sign;
    for (U i=0; i<8; i++) y[out++] = m >> (8*i);
    for (U i=0; i<4; i++) y[out++] = e >> (8*i);
    return out;
}

static U decode(const B *x, U start, U end, B *y, U out, U limit) {
    U p = start+1, header = out;
    out += 3;
    if (out > limit) return FULL;
    while (p < end-1) {
#ifdef COPY8
        if (p+8 < end && out+8 <= limit) {
            uint64_t w;
            memcpy(&w, x+p, 8);
            if (plain(w)) {
                memcpy(y+out, &w, 8);
                p += 8;
                out += 8;
                continue;
            }
        }
#endif
        U c = x[p++];
        if (c == '\\') {
            c = x[p++];
            switch (c) {
            case 'b': c = 8; break;
            case 'f': c = 12; break;
            case 'n': c = 10; break;
            case 'r': c = 13; break;
            case 't': c = 9; break;
            case 'u':
                c = unicode(x,&p,end);
                if (c >= 128) {
                    U k = 2 + (c >= 2048) + (c >= 65536);
                    if (out+k > limit) return FULL;
                    y[out] = (k==2 ? 192 : k==3 ? 224 : 240) | (c >> (6*(k-1)));
                    for (U j=1; j<k; j++) y[out+j] = 128 | ((c >> (6*(k-1-j))) & 63);
                    out += k;
                    continue;
                }
            }
        }
        if (out == limit) return FULL;
        y[out++] = c;
    }
    put24(y+header,out-header-3);
    return out;
}

static U record(const B *x, B *y, U tag, U start, U end, U out, U limit, U mode) {
    if (out + 7 > limit) return FULL;
    y[out] = tag;
    put24(y+out+1,start);
    put24(y+out+4,end);
    out += 7;
    if (mode && (tag == 'k' || tag == '"')) return decode(x,start,end,y,out,limit);
    if (mode && tag == '0') return decimal(x,start,end,y,out,limit);
    return out;
}

U bench(const B *restrict x, B *restrict y, U n, U limit, U mode) {
    if (n > CAP || limit > CAP || mode > 1) return FULL;
    B stack[128];
    U depth=0, p=space(x,0,n), out=0;
    bool child=true;
    while (p<n) {
        U close = depth ? stack[depth-1] : 0;
        if (child && close == '}') {
            if (x[p] != '"') return BAD(p);
            U key=quoted(x,p,n);
            if (!key) return BAD(p);
            out=record(x,y,'k',p,key,out,limit,mode);
            if (out>limit) return out;
            p=space(x,key,n);
            if (p == n || x[p] != ':') return BAD(p);
            p=space(x,p+1,n);
            if (p == n) return BAD(p);
        }
        U start=p, c=x[p], tag=c;
        if (child) {
            child=false;
            if (c=='{' || c=='[') {
                if (depth==128) return BAD(p);
                stack[depth++]=c+2;
                U next=space(x,++p,n);
                child=next==n || x[next]!=c+2;
            } else if (c=='"') p=quoted(x,p,n);
            else if (c=='-' || (c>='0' && c<='9')) {tag='0'; p=number(x,p,n);}
            else if (c=='n' && n-p>=4 && !memcmp(x+p,"null",4)) p+=4;
            else if (c=='t' && n-p>=4 && !memcmp(x+p,"true",4)) p+=4;
            else if (c=='f' && n-p>=5 && !memcmp(x+p,"false",5)) p+=5;
            else return BAD(p);
            if (!p) return BAD(start);
        } else {
            if (!depth) return BAD(p);
            if (c==',') {child=true; p=space(x,p+1,n); continue;}
            if (c!=close) return BAD(p);
            depth--;
            p++;
        }
        out=record(x,y,tag,start,p,out,limit,mode);
        if (out>limit) return out;
        p=space(x,p,n);
    }
    return depth || child ? BAD(n) : out;
}
