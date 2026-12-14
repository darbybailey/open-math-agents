// Restricted axial-shell transfer for Q0. Adapted from wide_flood.cpp.
#include <iostream>
#include <tuple>

#include <vector>
#include <algorithm>
#include <map>
#include <array>
#include <string>
#include <fstream>
#include <stdexcept>

using namespace std;
using Z=__uint128_t;
string decimal(Z n){if(n<10)return string(1,char(48+n));return decimal(n/10)+char(48+n%10);}
istream& operator>>(istream& in,Z& value){
 string s;if(in>>s){value=0;for(char d:s){if(d<'0'||d>'9'||value>(Z(-1)-9)/10)throw runtime_error("Bad integer");value=value*10+(d-'0');}}
 return in;
}
void add(Z& a, Z b){if(Z(-1)-a<b) throw runtime_error("Overflow");a+=b;}
using Parts=vector<int>;
struct Arc {int target,weight,height;};
int main(int argc,char **argv){
 if(argc!=2) throw runtime_error("Specify the reference table");
 ifstream inp(argv[1]);string header;getline(inp,header);
 vector<array<Z,3>> reference;
 int row;Z c,t,r;
 while(inp>>row>>c>>t>>r){
  if(row!=int(reference.size()))throw runtime_error("Missing row");
  reference.push_back({c,t,r});
 }
 const int K=int(reference.size())-1;
 if(K!=176)throw runtime_error("Incomplete test");
 // Slots 0,1,...,5 run up x=0. Slots 6,...,10 run up x=1.
 int nbr[11]={};
 for(int i=0;i<11;i++)for(int j=0;j<11;j++){
  if((abs(i-j)==1 && (i>=6)==(j>=6))||(abs(i-j)==5 && (i>=6)!=(j>=6)))nbr[i]|=1<<j;
 }
 vector<Parts> st{{1}};
 map<Parts,int> id{{{1},0}};
 vector<vector<Arc>> go;
 for(size_t s=0;s<st.size();s++){
  auto before=st[s];
  go.emplace_back();
  for(int mask=1;mask<2048;mask++){
   int cost=(mask&1)+4*__builtin_popcount(mask&126)+8*__builtin_popcount(mask&1920);
   if(cost>25)continue;
   int req=1;for(int i=1;i<11;i++)if(mask&(1<<i))req=max(req,1+(i<=5?i:i-5));
   bool OK=true;
   for(int component:before)if(!(component&mask))OK=false;
   if(!OK)continue;
   Parts part;
   for(int left=mask;left;){
    int seen=left&-left,old=0;
    while(old!=seen){
     old=seen;
     for(int z=old;z;z&=z-1) seen|=mask&nbr[__builtin_ctz(z)];
     for(int v:before)if(v&seen)seen|=mask&v;
    }
    left^=seen;part.push_back(seen);
   }
   auto dst=id.emplace(part,int(st.size()));
   if(dst.second) st.push_back(part);
   go[s].push_back({dst.first->second,cost,req});
  }
 }

 vector<vector<Z>> count(st.size(),vector<Z>(K+1));
 vector<Z>E(K+1),Q(K+1);
 map<tuple<int,int,int>,Z> low;
 for(int z=1;z<=5;z++){
  map<tuple<int,int,int>,Z> following;
  for(auto &q:low){
   auto [state,w,hit]=q.first;
   for(auto a:go[state])if(a.height<=z+1){
    int target=a.target,cost=a.weight,mask=0;
    for(int x:st[target])mask|=x;
    if(z==1&&(mask&64))continue;
    if(mask>>z&1)cost-=2;
    if(z>=2&&(mask>>(z+5)&1))cost-=4;
    if(w+cost<=K)add(following[{target,w+cost,(hit||a.height==z+1)}],q.second);
   }
  }
  // initial layer acting alone
  for(int mask=1;mask<2048;mask++){
   if(z==1&&(mask&65))continue;
   bool allowed=true,hit=false;
   int price=0;
   for(int i=0;i<11;i++)if(mask>>i&1){
    int y=i<=5?i:i-5;if(y>z)allowed=false;if(y==z)hit=true;
    price+=i==0?1:(i<=6?4:8);
   }
   if(!allowed||price>25)continue;
   if(mask>>z&1)price-=2;
   if(z>=2&&(mask>>(z+5)&1))price-=4;
   if(price>K)continue;
   Parts parts;
   for(int left=mask;left;){
    int s=left&-left,old=0;
    while(old!=s){
     old=s;
     for(int j=s;j;j&=j-1)s|=mask&nbr[__builtin_ctz(j)];
    }
    left^=s;parts.push_back(s);
   }
   if(id.count(parts))add(following[{id.at(parts),price,int(hit)}],1);
  }
  low.swap(following);
  for(auto&q:low){auto [s,k,hit]=q.first;
   if(!hit)continue;
   if(st[s].size()==1&&(st[s][0]&1))add(E[k],q.second);
   if(z==5)for(auto a:go[s])if(k+a.weight<=K)add(count[a.target][k+a.weight],q.second);
  }
 }
 for(int k=1;k<=K;k++){
  for(int s=0;s<int(st.size());s++){
   auto& x=count[s][k];if(!x)continue;
   if(st[s].size()==1&&(st[s][0]&1))add(E[k],x);
   for(auto a:go[s])if(k+a.weight<=K)add(count[a.target][k+a.weight],x);
  }
  Q[k]=E[k];for(int j=1;j<k;j++){if(Q[j] && reference[k-j][1]>Q[k]/Q[j])throw runtime_error("Negative remainder"); Q[k]-=Q[j]*reference[k-j][1];}
  cout<<k<<" "<<decimal(Q[k])<<" "<<decimal(E[k])<<"\n";
 }
}
