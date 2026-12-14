// Check A376971 with a different root, frontier ordering, vertex weights and bounds.
// Coordinates actual/2 = (x,y,z) + parity*(1/2,1/2,1/2), x<=y<=z.
// The second coordinate-swap mirror furnishes the canonical root of each animal.
#include <algorithm>
#include <array>
#include <queue>
#include <utility>
#include <functional>
#include <iostream>
#include <cstdint>
#include <vector>
#include <cstdlib>
#include <stdexcept>
using namespace std;
constexpr int MAX_N=318;
struct Vertex {
  int flags, cost, degree, nbr[6];
  int dist[2]={1000000,1000000};
  bool marked=false;
};
vector<Vertex> graph;

uint64_t totals[MAX_N+1],visits;
int cap, root;
void step(int v, int start, int mass, int flags, int gap0, int gap1, const int* queue=nullptr){
  auto& cur=graph[v];
  ++visits;
  mass+=cur.cost;
  flags|=cur.flags;
  if(flags==7) ++totals[mass];
  gap0=min(gap0,cur.dist[0]);
  gap1=min(gap1,cur.dist[1]);
  if(mass+max({1,gap0,gap1})>cap) return;
  int frontier[6*(MAX_N/6+2)];
  if(start) copy_n(queue,start,frontier);
  int end=start;
  for(int i=0;i<cur.degree;++i){
    int j=cur.nbr[i];
    if(j<=root || graph[j].marked || graph[j].cost+mass>cap) continue;
    graph[j].marked=true;
    frontier[end++]=j;
  }
  // All queued or previously rejected cells stay marked until this call exits.

  for(int i=end-1;i>=0;--i){
    int j=frontier[i];
    if(graph[j].cost+mass<=cap) step(j,i,mass,flags,gap0,gap1,frontier);
  }
  for(int i=start;i<end;++i)graph[frontier[i]].marked=false;
}
void run(int parity){
  graph.clear();
  int side=(cap-1-parity)/2+1;
  vector<int> index(side*side*side,-1);
  vector<array<int,3>> triples;
  auto key=[=](int x,int y,int z){return (x*side+y)*side+z;};
  int roots=0;
  for(int pass=0;pass<2;++pass)
  for(int z=0;z<side;++z)
  for(int y=0;y<=z;++y)
  for(int x=0;x<=y;++x){
    if((y!=z)!=pass) continue;
    int cost=48;
    if(x==y && y==z)cost/=6;
    else if(x==y || y==z)cost/=2;
    if(!parity)cost>>=((x==0)+(y==0)+(z==0));
    if(!pass)++roots;
    index[key(x,y,z)]=graph.size();
    triples.push_back({x,y,z});
    graph.push_back({(x==0)+2*(x==y)+4*(y==z),cost,0,{}});
  }
  for(int i=0;i<(int)triples.size();++i){
    auto& v=graph[i];
    for(int j=0;j<3;++j)
    for(int d:{-1,1}){
      auto p=triples[i];p[j]+=d;
      if(p[0]<0 || p[2]>=side || p[0]>p[1] || p[1]>p[2])continue;
      v.nbr[v.degree++]=index[key(p[0],p[1],p[2])];
    }
  }
  // Distance to each wall, excluding the cost of the current vertex.
  for(int d=0;d<2;++d){
    using node=pair<int,int>;
    priority_queue<node,vector<node>,greater<node>> heap;
    for(int i=0;i<(int)graph.size();i++){
      if(graph[i].flags & (1<<d)){graph[i].dist[d]=0;heap.emplace(0,i);}
    }
    while(!heap.empty()){
      auto [c,i]=heap.top();heap.pop();
      auto &v=graph[i];
      if(c!=v.dist[d]) continue;
      int alt=c+v.cost;
      for(int j=0;j<v.degree;++j){
        auto &w=graph[v.nbr[j]];
        if(alt<w.dist[d]){w.dist[d]=alt;heap.emplace(alt,v.nbr[j]);}
      }
    }
  }
  for(root=0;root<roots;++root)if(graph[root].cost<=cap)step(root,0,0,0,cap+1,cap+1);
}
int main(int argc,char**argv){
  cap=argc==1?240:atoi(argv[1]);
  if(cap<2 || cap>MAX_N)return 1;
  run(0);run(1);
  cerr<<"Nodes visited "<<visits<<"\n";
  for(int i=1;i<=cap;++i)cout<<i<<' '<<totals[i]<<'\n';
}
