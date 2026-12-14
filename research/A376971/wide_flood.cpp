// Independent flood-fill replay for the 11-position strict-tail calculation.
// Compile with c++ -std=c++17 -O3 wide_flood.cpp -o wide_flood and run ./wide_flood wide.txt
#include <iostream>
#include <vector>
#include <algorithm>
#include <map>
#include <array>
#include <string>
#include <fstream>
#include <stdexcept>

using namespace std;
using Z=__uint128_t;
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
 // Each state is keyed by cost and height, merging heights from 6 onward.
 vector<vector<Z>> count(st.size(),vector<Z>(K+1));
 vector<Z>C(K+1),T(K+1),R(K+1);
 C[0]=T[0]=1;
 map<pair<int,int>,Z> low{{{0,1},1}};
 for(int z=1;z<=5;z++){
  map<pair<int,int>,Z> upcoming;
  for(auto &p:low){
   auto [s,k]=p.first;auto &v=p.second;
   if(st[s].size()==1){add(C[k],v);if(st[s][0]&1)add(T[k],v);}
   for(auto a:go[s])if(a.height<=z+1 && k+a.weight<=K){
    if(z==5)add(count[a.target][k+a.weight],v);
    else add(upcoming[{a.target,k+a.weight}],v);
   }
  }
  low.swap(upcoming);
 }
 for(int k=1;k<=K;k++){
  for(int s=0;s<int(st.size());s++){
   auto &v=count[s][k];if(!v)continue;
   if(st[s].size()==1){add(C[k],v);if(st[s][0]&1)add(T[k],v);}
   for(auto a:go[s])if(k+a.weight<=K)add(count[a.target][k+a.weight],v);
  }
  R[k]=T[k];for(int j=1;j<k;j++) {if(R[j] && R[k]/R[j]<T[k-j])throw runtime_error("Overdraft");R[k]-=R[j]*T[k-j];}
  if(reference[k]!=array<Z,3>{C[k],T[k],R[k]})throw runtime_error("Count mismatch");
 }
 cout<<"All "<<K<<" rows passed, "<<st.size()<<" frontier states.\n";
}
