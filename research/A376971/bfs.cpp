#include <array>
#include <vector>
#include <iostream>
#include <cstdint>
#include <cassert>
#include <algorithm>
using namespace std;
struct Point { int x,y,z; };
vector<Point> v;
constexpr int MAXW=28;
int64_t counts[2][29][112];
int group;
int price(Point p){
 int a[3]={p.x,p.y,p.z};
 int c=0;
 do {
  c+=1<<((p.x>0)+(p.y>0)+(p.z>0));
 }while(next_permutation(a,a+3));
 assert(c%6==0);
 return c/6;
}
int bfs(int top){
 int n=v.size();
 bool xy=false,x0=false;
 int port[3]={-1,-1,-1};
 for(int i=0;i<n;++i){
  auto p=v[i];xy|=p.x==p.y;x0|=!p.x;
  if(p.z==top&&p.y<2)port[p.x+p.y]=i;
 }
 if(!xy||!x0)return 0;
 uint64_t left=(uint64_t(1)<<n)-1;
 int code=0;
 for(int r=0;r<3;++r){
  if(port[r]<0 || !((left>>port[r])&1))continue;
  uint64_t stack=uint64_t(1)<<port[r];
  while(stack){
   int curr=__builtin_ctzll(stack); stack&=stack-1;
   left^=uint64_t(1)<<curr;
   auto p=v[curr];
   for(int t=r;t<3;t++)if(port[t]==curr)code+=(r+1)*(t==0?100:t==1?10:1);
   for(uint64_t l=left;l;l&=l-1){
    int i=__builtin_ctzll(l);
    auto q=v[i];
    if(abs(p.x-q.x)+abs(p.y-q.y)+abs(p.z-q.z)==1)
       stack|=uint64_t(1)<<i;
   }
  }
 }
 return left?0:code;
}
void walk(int h,int mass){
 int c=bfs(h);if(c)counts[group][mass][c]++;
 for(int m=1;m<8;++m){
  int w=mass+(m&1)+4*__builtin_popcount(m>>1);
  if(w>MAXW)continue;
  int n=v.size();
  if(m&1)v.push_back({0,0,h+1});
  if(m&2)v.push_back({0,1,h+1});
  if(m&4)v.push_back({1,1,h+1});
  walk(h+1,w);v.resize(n);
 }
}
int main(){
 group=0;
 for(int m=0;m<4;++m){
  v={{0,0,1},{0,0,2}};
  if(m&1)v.push_back({0,1,2});
  if(m&2)v.push_back({1,1,2});
  walk(2,2+4*__builtin_popcount(m));
 }
 group=1;
 for(int h:{2,3}){
  vector<Point> seed;
  for(int x=0;x<=h;++x)for(int y=x;y<=h;++y)for(int z=y;z<=h;++z)
   if(x!=z && (z>1||y))seed.push_back({x,y,z});
  for(int i=1;i<1<<seed.size();++i){
   int w=0; v.clear();
   bool touch=false,terminal=false;
   for(int j=0;j<seed.size();j++)if((i>>j)&1){
    auto p=seed[j];v.push_back(p);w+=price(p);
    if(p.y==p.z&&(h==2||p.z==3))touch=true;
    if(p.z==h&&p.y<=1)terminal=true;
   }
   if(w<=MAXW&&touch&&terminal)walk(h,w);
  }
 }
 for(int i=0;i<=1;i++)for(int w=0;w<=28;w++)for(int st:{3,20,22,100,101,103,110,111})
  cout<<i<<" "<<w<<" "<<st<<" "<<counts[i][w][st]<<"\n";
}
