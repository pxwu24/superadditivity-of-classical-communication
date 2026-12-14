/* Deterministic integer dot products. Data are signed q = 2^48 numerators.
   A complex matrix has two consecutive entries (real, imaginary).
   For each dot at most 2*819 operands of magnitude < 2^57 contribute
   products. Every sum of absolute products is < 2^125. */
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API __attribute__((visibility("default")))
#endif
typedef long long I;
typedef __int128 Z;
_Static_assert(sizeof(I)==8 && sizeof(Z)==16, "integer widths");
#define LIMIT (((I)1)<<57)
#define Q (((I)1)<<48)
static int valid(Z x){ return x > -LIMIT && x < LIMIT; }
static int scan(const I *a,int n){
    for(int i=0;i<n;i++) if(!valid(a[i])) return 0;
    return 1;
}
static int store(Z v,I *p) {
    Z t=((v>=0?v:-v)+(Q>>1))>>48;
    if(t>=LIMIT) return 0;
    *p=v>=0?(I)t:-(I)t; return 1;
}
/* B is given transposed (no conjugation). Each flag 1 means real,
   2 means complex. Sparse rows of A use the same formula. */
API int dots(int m,int n,int k,int ca,int cb,const I *A,const I *B,I *C) {
    if(m<1||m>819||n<1||n>819||k<1||k>819||
       (ca!=1&&ca!=2)||(cb!=1&&cb!=2)) return 1;
    if(!scan(A,m*k*ca)||!scan(B,n*k*cb)) return 2;
    for(int i=0;i<m;i++){
        const I *a=A+i*k*ca;
        int ix[819],s=0;
        for(int p=0;p<k;p++) if(a[p*ca] || (ca==2&&a[2*p+1])) ix[s++]=p;
        for(int j=0;j<n;j++){
            const I *b=B+j*k*cb;
            Z re=0,im=0;
            if(ca==1 && cb==1){
                for(int h=0;h<k;h++) re+=(Z)a[h]*b[h];
            }else if(ca==2&&cb==2){
                if(s*3<2*k){
                    for(int h=0;h<s;h++){
                        int p=2*ix[h];
                        re+=(Z)a[p]*b[p]-(Z)a[p+1]*b[p+1];
                        im+=(Z)a[p]*b[p+1]+(Z)a[p+1]*b[p];
                    }
                }else{
                    for(int p=0;p<2*k;p+=2){
                        re+=(Z)a[p]*b[p]-(Z)a[p+1]*b[p+1];
                        im+=(Z)a[p]*b[p+1]+(Z)a[p+1]*b[p];
                    }
                }
            }else{
                /* product with a real operand */
                for(int h=0;h<s;h++){
                    int p=ix[h];
                    re+=(Z)a[p*ca]*b[p*cb];
                    im+=ca==2?(Z)a[2*p+1]*b[p]:(Z)a[p]*b[2*p+1];
                }
            }
            if(!store(re,C++)) return 3;
            if((ca==2||cb==2)&&!store(im,C++)) return 3;
        }
    }
    return 0;
}
/* For each (u,v) contract the row of packed, real Gram entries with
   selected entries of the conjugated L' supplied in H. Selection and
   the bounds for every index are checked once by the Python caller. */
API int contract(int count, const I *group,const I *start,const I *edge,
                 const I *gram,const I *H,I *out){
    if(count!=819*819 || !scan(H,2*625))return 1;
    for(int r=0;r<count;r++){
        int g=(int)group[r];
        int lo=(int)start[g],hi=(int)start[g+1];
        Z re=0,im=0;
        for(int t=lo;t<hi;t++){
            int j=2*(int)edge[t];
            I v=*gram++;
            re+=(Z)H[j]*v;
            im+=(Z)H[j+1]*v;
        }
        if(!store(re,out++)||!store(im,out++))return 2;
    }
    return 0;
}
/* Factor proposal only. No inference relies on this algorithm succeeding
   or approximating a particular factor. The caller recomputes R R* and
   checks every component of the original slack against that product. */
static I isqrt128(Z z) {
    I a=0;
    for(I s=LIMIT/2;s;s>>=1) if((Z)(a+s)*(a+s)<=z) a+=s;
    return a;
}
API int propose(int n,const I *S,I *R){
    if(n<1||n>195||!scan(S,n*n*2))return 1;
    for(int i=0;i<n;i++){
        for(int j=0;j<=i;j++){
            int slot=2*(i*n+j);
            Z re=(Z)S[slot]*Q, im=(Z)S[slot+1]*Q;
            for(int k=0;k<j;k++){
                const I *x=R+2*(i*n+k),*y=R+2*(j*n+k);
                re-=(Z)x[0]*y[0]+(Z)x[1]*y[1];
                im-=(Z)x[1]*y[0]-(Z)x[0]*y[1];
            }
            if(i==j){
                if(re<=0||re>=(Z)LIMIT*LIMIT)return 2;
                R[slot]=isqrt128(re); R[slot+1]=0;
            }else{
                I d=R[2*j*(n+1)];
                re/=d; im/=d;
                if(!valid(re)||!valid(im))return 3;
                R[slot]=(I)re; R[slot+1]=(I)im;
            }
        }
    }
    return 0;
}
