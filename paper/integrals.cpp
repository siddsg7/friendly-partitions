// Directed star bounds. Input is generated locally by tables.py.
#include <array>
#include <cstdint>
#include <cstdio>
#include <algorithm>
#include <cassert>
using namespace std;
using I=int64_t;
constexpr I G=100000000, H=8192, M=8*H, n=17, m=8;
using Table=array<I,2*M+1>;
I readnum(){I x; auto v=fread(&x,sizeof(I),1,stdin); assert(v==1);return x;}
void readtab(Table& a){auto k=fread(a.data(),sizeof(I),a.size(),stdin);assert(k==a.size());}
Table F,P;
struct Row{
    I d,h,c,A[8],B[8];
    Table L,Q;
};
Row rows[n];
inline I tab(const Table& a,I x){
    if(x>=8*G)return a[2*M];
    if(x<=-8*G)return a[0];
    I y=H*(x+8*G),j=y/G;
    return a[j]+(a[j+1]-a[j])*(y-j*G)/G;
}
inline I sg(I a){return a<0?-1:1;}
I quant(I p,bool upper){
    I a=-G,b=G;
    p+=upper?5:-5;
    assert(tab(F,a)<p && p<tab(F,b));
    while(b-a>1){
        I c=a+(b-a)/2;
        if(tab(F,c)<p)a=c;else b=c;
    }
    return upper?b:a;
}
inline I loT(const Row& r,I j,I x,I z){
    return ((r.A[j]-2*sg(x))*x-(r.B[j]+2*sg(z))*z)/G-1;
}
// Upper contribution at one center value, with the cursor placed at U.
inline I bound(const Row& r,I t,I U,I base) {
    if(r.d==2 || r.h<1) return G-tab(F,t)+2;
    I a=U,Fa=tab(F,U);
    I ans=base;
    for(I i=1;i<=m;i++){
        I b=U+i*(t-U)/m, Fb=tab(F,b);
        I arg=(r.d-1)*U+a;
        I y=arg*(r.c-(arg<0? -1:0))/G-1;
        I q=max(I(0),tab(r.Q,y)-6);
        I mass=max(I(0),Fb-Fa-4);
        ans-=(q*mass)/G;
        a=b;Fa=Fb;
    }
    return ans;
}
int main(){
    I g=readnum(),mm=readnum(),hh=readnum(),nn=readnum(),count=readnum();
    assert(g==G && mm==M && hh==H && nn==n);
    for(auto& r:rows){
        r.d=readnum();r.h=readnum();r.c=readnum();
        for(I j=2;j<=7;j++){r.A[j]=readnum();r.B[j]=readnum();}
    }
    readtab(F);readtab(P);
    for(auto& r:rows) if(r.d>=3 && r.h>=1){readtab(r.L);readtab(r.Q);}
    for(I step=0;step<count;step++){
        I p=readnum(),u[n],t[n],v[n],sum[n][n]={};
        for(I j=0;j<n;j++){
            u[j]=readnum();
            t[j]=quant(p*(G/1000)+u[j],false);
            v[j]=quant(p*(G/1000)+(rows[j].d==2?0:u[j]),true);
        }
        I t0=quant(p*(G/1000),false);
        for(I i=0;i<n;i++){
            auto& r=rows[i];
            if(r.d==2 && r.h>=1)continue;
            for(I l=0;l<3500;l++){
                I z=v[i]-(2*l+1)*(G/1000);
                I density=tab(P,z)+2;
                I U=0,base=0;
                if(r.d>=3 && r.h>=1){
                    U=50*G;
                    for(I j=2;j<=7;j++)U=min(U,loT(r,j,t0,z));
                    base=G-tab(F,U)+2-tab(r.L,U)+6;
                }
                for(I j=0;j<n;j++){
                    if(r.d==2 && rows[j].d==2)continue;
                    I T=loT(r,rows[j].d,t[j],z);
                    I cost=bound(r,T,U,base);
                    sum[i][j]+=(density*max(I(0),cost)+G-1)/G;
                }
            }
        }
        printf("%lld",(long long)p);
        for(I i=0;i<n;i++)for(I j=i;j<n;j++)
            printf(" %lld",(long long)((sum[i][j]+sum[j][i]+499)/500));
        puts("");
    }
    return 0;
}
