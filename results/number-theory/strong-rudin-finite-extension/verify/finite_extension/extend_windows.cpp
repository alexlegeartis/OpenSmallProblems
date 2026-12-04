#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using U=uint64_t;
using V=__uint128_t;
std::unordered_set<U> tb[13];
const U W=(U(1)<<52)-1;
std::vector<int> pos(U b){std::vector<int> r;while(b){int i=__builtin_ctzll(b);r.push_back(i);b&=b-1;}return r;}
U canonical(U b){
 auto I=pos(b);int a=I[0],g=0;for(int i:I)g=std::gcd(g,i-a);
 int H=(I.back()-a)/g;U x=0,y=0;
 for(int i:I){int j=(i-a)/g;x|=U(1)<<j;y|=U(1)<<(H-j);}return std::min(x,y);
}
void small(int L,int k,int s,U b,std::vector<U>&out){
 if(!k){out.push_back(b);return;}
 for(int i=s;i<=L-k;i++)small(L,k-1,i+1,b|(U(1)<<i),out);
}
std::vector<U> expand(int k,int L){
 std::vector<U> out;if(k<0||k>L)return out;
 if(k<=4){small(L,k,0,0,out);return out;}
 if(k>12)return out;
 for(U b:tb[k]){
  auto I=pos(b);int H=I.back();if(H>=L)continue;
  U rev=0;for(int i:I)rev|=U(1)<<(H-i);
  for(int d=1;d*H<L;d++){
   U x=0,y=0;for(int i:I){x|=U(1)<<(d*i);y|=U(1)<<(d*(H-i));}
   for(int t=0;t<L-d*H;t++){out.push_back(x<<t);if(rev!=b)out.push_back(y<<t);}
  }
 }
 return out;
}
int baseline(int N){int u=0;while((u+1)*(u+1)<=24*N-23)u++;return (u+1)/6+(u+5)/6;}
int known(int N){int low[]={0,1,2,3,3,4,4};return N<=6?low[N]:baseline(N);}
bool allowed(V b,int N){
 for(int t=1;t<=N-52;t++){
  U x=U(b>>t)&W;int k=__builtin_popcountll(x);
  if(k>12)return false;
  if(k>=5&&!tb[k].count(canonical(x)))return false;
 }
 return true;
}
int main(int argc,char**argv){
 for(int k=5;k<=12;k++){
  std::ifstream f("finite_extension/gjx_data/TB"+std::to_string(k)+".sage");
  if(!f){std::cerr<<"Missing source data\n";return 2;}
  std::string s((std::istreambuf_iterator<char>(f)),{});size_t i=s.find('[');U x=0;bool in=false;
  for(;i<s.size();i++){char c=s[i];if(c>='0'&&c<='9'){x=10*x+c-'0';in=true;}else if(in){tb[k].insert(x);x=0;in=false;}}
 }
 for(int z=1;z<argc;z++){
  std::string arg=argv[z];auto sep=arg.find(':');int N=std::stoi(arg),target=sep==std::string::npos?baseline(N)+1:std::stoi(arg.substr(sep+1));
  if(N<53||N>104){std::cerr<<"Use 53<=N<=104\n";return 2;}
  if(target-known(N-52)<5){std::cerr<<"Low-cardinality prefix cases not implemented\n";return 2;}
  auto start=std::chrono::steady_clock::now();uint64_t candidates=0,survivors=0;
  std::ofstream file("finite_extension/windows_"+std::to_string(N)+"_"+std::to_string(target)+".txt");
  for(int k=std::max(5,target-known(N-52));k<=std::min(12,target);k++){
   auto tails=expand(target-k,N-52);if(tails.empty())continue;
   auto prefixes=expand(k,52);
   for(U p:prefixes)for(U t:tails){
    candidates++;V b=V(p)|(V(t)<<52);
    if(allowed(b,N)){
     survivors++;for(int i=0;i<N;i++)if((b>>i)&1)file<<i<<' ';file<<'\n';
    }
   }
  }
  double secs=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
  std::cout<<"{\"N\":"<<N<<",\"target\":"<<target<<",\"candidates\":"<<candidates<<",\"survivors\":"<<survivors<<",\"seconds\":"<<secs<<"}"<<std::endl;
 }
}
