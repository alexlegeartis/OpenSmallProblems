#include <bits/stdc++.h>
using namespace std;
using Mask=uint64_t;
using Wide=__uint128_t;
constexpr int N=10,E=45;
int ei[N][N];
struct Row {
 int pin;
 array<int,N> c;
 vector<pair<int,int>> eq,ne,lt;
 Wide witness=0;
};
vector<pair<int,int>> capLt;
vector<array<int,4>> quad;
Row row(int p,array<int,N> c,bool ordered){
 Row out;out.pin=p;out.c=c;
 for(int u=0;u<N;u++)for(int v=u+1;v<N;v++)if(u!=p&&v!=p){
   int a=ei[p][u],b=ei[p][v];
   if(c[u]==c[v]){
    out.eq.push_back({a,b});
    out.witness|=Wide(1)<<(2*ei[u][v]+((u<p&&p<v)?0:1));
   }else{
    out.ne.push_back({a,b});
    if(ordered)out.lt.push_back(c[u]<c[v]?make_pair(a,b):make_pair(b,a));
   }
 }
 return out;
}
vector<Row> palette(int p,vector<int> left,vector<int> right){
 vector<Row> out;
 for(int m=0;m<16;m++) if(__builtin_popcount(m)==(int)left.size())
 for(int w=0;w<16;w++) if(__builtin_popcount(w)==(int)right.size()){
  array<int,N> c;c.fill(-1);
  auto put=[&](vector<int>& v,int mask){int j=0;for(int z=0;z<4;z++)if(mask&(1<<z))c[v[j++]]=z;};
  put(left,m);put(right,w);
  vector<int> free; for(int j=0;j<N;j++)if(p!=j&&c[j]<0)free.push_back(j);
  function<void(size_t)> go=[&](size_t k){
   if(k==free.size()){out.push_back(row(p,c,true));return;}
   for(int z=0;z<4;z++){c[free[k]]=z;go(k+1);}
  };go(0);
 }
 return out;
}
int root(array<int,E>& d,int a){return d[a]==a?a:d[a]=root(d,d[a]);}
bool ok(const vector<const Row*>& rows){
 Wide seen=0;
 array<int,E> cl; iota(cl.begin(),cl.end(),0);
 for(auto v:rows){
  if(seen&v->witness)return false;
  seen|=v->witness;
  for(auto [a,b]:v->eq)cl[root(cl,b)]=root(cl,a);
 }
 for(int i=0;i<E;i++)cl[i]=root(cl,i);
 for(auto v:rows)for(auto [a,b]:v->ne)if(cl[a]==cl[b])return false;
 array<Mask,E> lt{};
 auto ins=[&](int a,int b){lt[a]|=Mask(1)<<b;};
 for(auto [a,b]:capLt)ins(cl[a],cl[b]);
 for(auto v:rows)for(auto [a,b]:v->lt)ins(cl[a],cl[b]);
 for(auto Q:quad){
  int a=cl[Q[0]],b=cl[Q[1]],c=cl[Q[2]],d=cl[Q[3]];
  if(a==c)ins(d,b);
  if(a==d)ins(c,b);
  if(b==c)ins(d,a);
  if(b==d)ins(c,a);
 }
 for(int k=0;k<E;k++)for(int i=0;i<E;i++)if(lt[i]&(Mask(1)<<k))lt[i]|=lt[k];
 for(int i=0;i<E;i++)if(lt[i]&(Mask(1)<<i))return false;
 auto le=[&](int a,int b){return a==b||(lt[a]&(Mask(1)<<b));};
 for(auto Q:quad){
  int a=cl[Q[0]],b=cl[Q[1]],c=cl[Q[2]],d=cl[Q[3]];
  if((le(a,c)&&le(b,d))||(le(a,d)&&le(b,c)))return false;
 }
 // Reject if any pin already has a strict chain of five known lengths.
 for(int p=0;p<N;p++){
  array<Mask,E> at{};
  for(int v=0;v<N;v++)if(v!=p){int a=cl[ei[p][v]];at[a]=1;}
  Mask bits=0;for(int i=0;i<E;i++)if(at[i])bits|=Mask(1)<<i;
  Mask next=bits;
  for(int level=1;level<5&&next;level++){
   Mask q=next;next=0;
   while(q){int x=__builtin_ctzll(q);q&=q-1;next|=lt[x]&bits;}
  }
  if(next)return false;
 }
 return true;
}
void solve(array<int,3> lens){
 capLt.clear();int u=0;
 vector<vector<int>> caps;
 for(int l:lens){vector<int> c;for(int j=0;j<=l;j++)c.push_back((u+j)%N); u+=l;caps.push_back(c);}
 for(auto &c:caps)
 for(int i=0;i<(int)c.size();i++)for(int j=i+1;j<(int)c.size();j++)for(int k=j+1;k<(int)c.size();k++){
  capLt.push_back({ei[c[i]][c[j]],ei[c[i]][c[k]]});
  capLt.push_back({ei[c[j]][c[k]],ei[c[i]][c[k]]});
 }
 vector<vector<Row>> p;
 for(int i=0;i<3;i++){
  auto next=caps[i], prev=caps[(i+2)%3];
  reverse(prev.begin(),prev.end());
  int pin=next.front();next.erase(next.begin());prev.erase(prev.begin());
  p.push_back(palette(pin,prev,next));
 }
 stable_sort(p.begin(),p.end(),[](auto&a,auto&b){return a.size()<b.size();});
 cerr<<"cap lengths "<<lens[0]<<","<<lens[1]<<","<<lens[2]<<" palettes ";
 for(auto &r:p)cerr<<r.size()<<" ";cerr<<"\n";
 vector<vector<Row>> aux;
 int used=0; for(auto &P:p)used|=1<<P[0].pin;
 for(int pin=0;pin<N;pin++)if(pin==1 && !(used>>pin&1)){
  vector<int> rest;for(int u=0;u<N;u++)if(u!=pin)rest.push_back(u);
  aux.emplace_back();auto &out=aux.back();
  array<int,N> c;c.fill(-1);
  function<void(size_t,int)> rec=[&](size_t j,int m){
   if(j==rest.size()){out.push_back(row(pin,c,false));return;}
   for(int z=0;z<min(4,m+1);z++){c[rest[j]]=z;rec(j+1,max(m,z+1));}
  };rec(0,0);
 }
 long long counts[4]{}; vector<const Row*> r;
 function<void(int)> go=[&](int j){
  if(j==4)throw runtime_error("A profile survived");
  auto &P=(j<3?p[j]:aux[j-3]);
  for(auto &q:P){
   r.push_back(&q);
   if(ok(r)){counts[j]++;go(j+1);}
   r.pop_back();
  }
 };
 go(0);
 for(auto x:counts)cerr<<x<<" ";cerr<<"\n";
 auto exp=lens[1]==4?array<long long,4>{3,81,5,0}:array<long long,4>{39,324,73,0};
 for(int j=0;j<4;j++) if(counts[j]!=exp[j])throw runtime_error("Unexpected prefix count");
}
int main(){
 int k=0;
 for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)ei[a][b]=ei[b][a]=k++;
 for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++)for(int d=c+1;d<N;d++){
  quad.push_back({ei[a][c],ei[b][d],ei[a][b],ei[c][d]});
  quad.push_back({ei[a][c],ei[b][d],ei[a][d],ei[b][c]});
 }
 solve({4,4,2});solve({4,3,3});
}
