// Finite verification for the y<=3 (or 3.5) chamber strip.
#include <array>
#include <vector>
#include <map>
#include <string>
#include <algorithm>
#include <stdexcept>
#include <iostream>
using namespace std;
using Z=__int128_t;
constexpr int N=1296, M=10, K=N-24;
using Row=array<Z,N+1>;
void require(bool b,string t){if(!b)throw runtime_error(t);}
string out(Z v){if(v<0)return "-"+out(-v);if(v<10)return to_string(int(v));return out(v/10)+char('0'+v%10);}
struct Layer{
    int bits,price;
    vector<int> parts;
};
int x[M],y[M],ne[M];
vector<Layer> layers[5];
vector<int> join(vector<int> old,Layer const& a){
    vector<int> v=a.parts;
    for(int bridge:old){
        int m=0,p=0;
        for(int u:v)if(u&bridge)m|=u;else v[p++]=u;
        if(!m)return {};
        v.resize(p);
        v.push_back(m);
    }
    sort(v.begin(),v.end());
    return v;
}
void build(int half,int omit){
    int id[4][4];
    for(int i=0,j=0;i<=3;i++)for(int a=0;a<=i;a++){
        x[j]=a;y[j]=i;id[a][i]=j;ne[j]=0;
        if(a)ne[j]|=1<<id[a-1][i];
        if(a<i)ne[j]|=1<<id[a][i-1];
        j++;
    }
    for(int z=0;z<=4;z++){
        layers[z].clear();
        int ok=0;
        for(int i=0;i<M;i++)
            if(y[i]<=z&&!((omit&1)&&x[i]==0)&&!((omit&2)&&x[i]==y[i]))ok|=1<<i;
        for(int mask=ok;mask;mask=(mask-1)&ok){
            Layer a{mask,0,{}};
            for(int i=0;i<M;i++)if(mask&(1<<i)){
                int signs=1<<((half||x[i])+(half||y[i])+(half||z));
                int perm=x[i]==z?1:(x[i]==y[i]||y[i]==z?3:6);
                a.price+=signs*perm;
                int m=1<<i,p=0;
                for(int u:a.parts)if(u&ne[i])m|=u;else a.parts[p++]=u;
                a.parts.resize(p);a.parts.push_back(m);
            }
            layers[z].push_back(a);
        }
    }
}
struct Node{
    vector<int> v;
    int price=0;
    vector<int> src;
};
vector<Node> nodes;
map<vector<int>,int> ids;
int intern(vector<int> const&v){
    auto it=ids.emplace(v,int(nodes.size()));
    if(it.second)nodes.push_back(Node{v,0,{}});
    return it.first->second;
}
struct Seed{int s,m;};
vector<Seed> seeds;
Row sumall;
void prefix(int z,vector<int> const& old,int mass,bool hit){
    if(old.empty()&&z<3)prefix(z+1,{},0,false);
    for(auto const&a:layers[z]){
        auto v=join(old,a);if(v.empty())continue;
        bool h=hit;
        for(int j=0;j<M;j++)if((a.bits&(1<<j))&&y[j]==z)h=true;
        int k=mass+a.price;
        if(z<3){
            if(h&&v.size()==1)sumall[k]++;
            prefix(z+1,v,k,h);
        }else if(h)seeds.push_back({intern(v),k});
    }
}
Z half_bound=0;
Row run(int half,int omit){
    build(half,omit);
    sumall.fill(0);seeds.clear();nodes.clear();ids.clear();
    prefix(0,{},0,false);
    int edges=0,W=0,B=0;
    for(int s=0;s<int(nodes.size());s++){
        auto old=nodes[s].v;
        for(auto const&a:layers[4]){
            auto v=join(old,a);if(v.empty())continue;
            int j=intern(v);nodes[j].price=a.price;
            nodes[j].src.push_back(s);edges++;W=max(W,a.price);
        }
    }
    if(half&&!omit){
        // A positive supersolution for all continuations on the half grid.
        Z den=1;for(int i=0;i<16;i++)den*=7;
        vector<Z> prices(nodes.size(),1);
        for(int it=0;;it++){
            require(it<1000,"no supersolution");
            vector<Z> next(nodes.size(),0);
            for(int j=0;j<(int)nodes.size();j++){
                int w=nodes[j].price;
                require(w>0&&w%24==0&&w<=384,"half-grid weight");
                Z piece=prices[j]*den;
                for(int i=0;i<w/24;i++)piece=(piece/7)*2;
                for(int s:nodes[j].src)next[s]+=piece;
            }
            for(Z&v:next){v=1+(v+den-1)/den;require(v<(Z(1)<<48),"large price");}
            if(next==prices)break;
            prices.swap(next);
        }
        for(auto e:seeds){
            Z v=prices[e.s];
            for(int j=0;j<e.m/24;j++)v=(2*v+6)/7;
            half_bound+=v;
        }
        cerr<<"half bound "<<out(half_bound)<<"\n";
    }
    vector<vector<Z>> f(N+1,vector<Z>(nodes.size()));
    for(auto e:seeds){f[e.m][e.s]++;B=max(B,e.m);}
    for(int n=1;n<=N;n++){
        for(int j=0;j<int(nodes.size());j++){
            auto const& a=nodes[j]; int w=a.price;
            require(w>0&&w%6==0,"bad weight");
            if(n>w){
                Z accum=f[n][j];
                auto const& src=f[n-w];
                for(int i:a.src){accum+=src[i]; if(accum>=(Z(1)<<124))throw runtime_error("overflow");}
                f[n][j]=accum;
            }
            if(a.v.size()==1){sumall[n]+=f[n][j]; if(sumall[n]>=(Z(1)<<124))throw runtime_error("sum overflow");}
        }
    }
    bool primary=(!half&&!omit),minor=(!half&&(omit==1||omit==2));
    cerr<<half<<" "<<omit<<" W "<<W<<" B "<<B<<" nodes "<<nodes.size()<<" edges "<<edges;
    if(minor){
        require(K>B+1&&K>W+62,"window too short");
        for(int n=K-W+1;n<=K;n++)for(int s=0;s<int(nodes.size());s++)
            require(2*f[n+24][s]<=7*f[n][s],"satellite");
    }
    if(primary){
        int H=K-W+1, end=K+720;
        require(H>B+2,"source");
        vector<vector<Z>> g(end+1,vector<Z>(nodes.size()));
        auto block=[&](int n){return (n-H)/24;};
        for(int n=H;n<=end;n++){
            if(n%6==3||n%6==5)continue;
            Z terminal=0;
            for(int s=0;s<int(nodes.size());s++){
                Z a=0;
                if(n<=K){
                    auto d=[&](int j){return (j%6? -1:1)*(f[j][s]-f[j-1][s]);};
                    a=(2*d(n+24)-7*d(n))>>(2*block(n));
                }else{
                    int j=n-nodes[s].price;
                    for(int i:nodes[s].src)a+=g[j][i];
                    a>>=(2*(block(n)-block(j)));
                }
                g[n][s]=a;
                if(nodes[s].v.size()==1)terminal+=a;
                if(n>end-W && a<0)throw runtime_error("negative state "+to_string(n));
            }
            if(n>K&&terminal<0)throw runtime_error("negative total "+to_string(n));
        }
    }
    cerr<<" PASS\n";
    return sumall;
}
int main(){
    array<array<Row,4>,2> b;
    for(int h:{0,1})for(int o=0;o<=3;o++)b[h][o]=run(h,o);
    Row A{};
    for(int n=1;n<=N;n++){
        for(int h:{0,1})for(int o=0;o<=3;o++)A[n]+=(o==1||o==2?-1:1)*b[h][o][n];
        require(n<62||(A[n-1]<A[n])==(n%6==0),"failed comparison");
        if(n>K&&(n%6!=3&&n%6!=5)){
            int u=n%6?n-1:n;
            int v=n%6?n:n-1;
            Z cert=b[0][0][u]-b[0][0][v]-b[0][1][u]-b[0][2][u]; for(int i=0;i<v/24;i++)cert=(2*cert)/7; cert-=half_bound;
            require(cert>0,"negative margin");
        }
        cout<<n<<" "<<out(A[n])<<"\n";
    }
}
