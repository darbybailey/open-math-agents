// Weighted orbit enumeration with a lexicographic first sign-mirror vertex.
// All job lengths are determined before counting. Runs with an optional job order.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
constexpr int N=276;
struct Site {
    int x,y,z,weight,degree=0;
    array<int,6> neighbor{};
    bool blocked=false;
};
vector<Site> sites;
vector<int> roots;
using Histogram=array<uint64_t,N+2>;
Histogram hist{};
uint64_t visits=0;
int root;
void grow(int id,int n,int gap1,int gap2,const int* old,int len,int az,int hi){
    ++visits;
    Site& v=sites[id];
    n+=v.weight;
    gap1=min(gap1,v.y-v.x);
    gap2=min(gap2,v.z-v.y);
    hi=max(hi,v.z); if(v.y==0)az=max(az,v.z); if(az==hi && !gap1 && !gap2 && (root==1?false:true)) ++hist[n]; if(root==1 && !gap2)return; if(root==1 && az==hi) ++hist[n+1];
    if(n+6*max({1,gap1,gap2})>N) return;
    int cand[6*(N/6+2)], m=0;
    // Keep untried old neighbors. A discarded overweight site stays overweight.
    for(int i=0;i<len;i++)if(n+sites[old[i]].weight<=N)cand[m++]=old[i];
    int keep=m;
    for(int i=0;i<v.degree;i++){
        int j=v.neighbor[i];
        if(j>root && !sites[j].blocked && n+sites[j].weight<=N){
            cand[m++]=j;
            sites[j].blocked=true;
        }
    }
    for(int i=0;i<m;++i) grow(cand[i],n,gap1,gap2,cand+i+1,m-i-1,az,hi);
    for(int i=keep;i<m;++i) sites[cand[i]].blocked=false;
}
void build(int parity){
    int side=(N-1-parity)/2+1;
    int first=sites.size();
    vector<int> ix(side*side*side,-1);
    auto key=[=](int x,int y,int z){return (x*side+y)*side+z;};
    for(int x=0;x<side;x++)for(int y=x;y<side;y++)for(int z=y;z<side;z++){
        int signs=1<<((parity||x)+(parity||y)+(parity||z));
        int perm=x==z ? 1 : x==y || y==z ? 3 : 6;
        ix[key(x,y,z)]=sites.size();
        if(x==0 && y<=N/6 && z-y<=N/6)roots.push_back(sites.size());
        sites.push_back({x,y,z,signs*perm});
    }
    for(int i=first;i<int(sites.size());++i){
        Site& v=sites[i];
        for(int j=0;j<3;j++)for(int d:{-1,1}){
            array<int,3> p{v.x,v.y,v.z};
            p[j]+=d;
            if(p[j]<0 || p[j]>=side)continue;
            sort(p.begin(),p.end());
            int k=ix[key(p[0],p[1],p[2])];
            if(k<0)throw logic_error("missing orbit");
            if(find(v.neighbor.begin(),v.neighbor.begin()+v.degree,k)==v.neighbor.begin()+v.degree)
                v.neighbor[v.degree++]=k;
        }
    }
}
int main(int argc,char**argv){
    build(0);
    if(argc==2 && string(argv[1])=="--plan"){
        cout<<"{\"through\":"<<N<<",\"lengths\":[";
        for(size_t i=0;i<roots.size();i++){
            auto& v=sites[roots[i]];
            int g=max(v.y,v.z-v.y);
            if(i)cout<<',';
            cout<<1+max(0,(N-v.weight)/6-g);
        }
        cout<<"]}\n";
        return 0;
    }
    vector<int> order;
    if(argc==1){
        for(int i=0;i<int(roots.size());++i) order.push_back(i);
    }else if(argc==2){
        ifstream f(argv[1]);
        char c;
        int k;
        if(!(f>>c) || c!='[')throw runtime_error("expected list");
        vector<bool> used(roots.size(),false);
        while(f>>k){
            if(k<0 || k>=int(roots.size()) || used[k])throw runtime_error("invalid job");
            used[k]=true;
            order.push_back(k);
            if(!(f>>c) || c!=',')break;
        }
        if(order.size()!=roots.size() || c!=']' || f>>c)throw runtime_error("invalid permutation");
    }else return 1;
    for(int j:order){
        root=roots[j];
        if(root!=0)grow(root,0,N,N,nullptr,0,-1,0);
    }
    cerr<<order.size()<<" jobs, "<<visits<<" visits\n";
    for(int n=1;n<=N+1;++n)cout<<n<<' '<<hist[n]<<'\n';
}
