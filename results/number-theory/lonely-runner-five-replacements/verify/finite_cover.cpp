#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

#ifndef WORDS
#define WORDS 8
#endif
using Bits=std::array<uint64_t,WORDS>;
struct Cache { Bits u{}; uint64_t hash=0; uint8_t budget=255; };
constexpr size_t CACHESIZE=1u<<21;
std::vector<Cache> memo(CACHESIZE);
std::vector<Bits> covers;
std::vector<std::vector<int>> coverers;
int nw,nt,n,maxv,maxchanges;
uint64_t calls=0,expanded=0,hits=0,dominated=0,cases=0;
std::vector<int> path,answer,failed_masks;
std::chrono::steady_clock::time_point start;
double seconds_limit;
double elapsed(){return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();}
bool empty(const Bits& u){for(int i=0;i<nw;i++)if(u[i])return false;return true;}
uint64_t hashbits(const Bits& u,int budget){
    uint64_t h=0x9e3779b97f4a7c15ULL^(uint64_t)budget;
    for(int i=0;i<nw;i++){
        uint64_t x=u[i]+0x9e3779b97f4a7c15ULL;
        x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
        x=(x^(x>>27))*0x94d049bb133111ebULL;
        h^=(x^(x>>31))+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);
    }
    return h;
}
bool equal(const Bits&a,const Bits&b){for(int i=0;i<nw;i++)if(a[i]!=b[i])return false;return true;}
bool subset(const Bits&a,const Bits&b){for(int i=0;i<nw;i++)if(a[i]&~b[i])return false;return true;}
struct Child {Bits u;int v,count;};
bool solve(const Bits& u,int budget){
    ++calls;
    if((calls&65535)==0 && elapsed()>seconds_limit)throw std::runtime_error("time_limit");
    if(empty(u)){answer=path;return true;}
    if(!budget)return false;
    uint64_t h=hashbits(u,budget);
    Cache &cache=memo[h&(CACHESIZE-1)];
    if(cache.budget==budget && cache.hash==h && equal(cache.u,u)){++hits;return false;}
    ++expanded;
    int bit=0;
    for(int i=0;i<nw;i++)if(u[i]){bit=64*i+std::countr_zero(u[i]);break;}
    if(budget==1){
        for(int v:coverers[bit])if(subset(u,covers[v])){answer=path;answer.push_back(v);return true;}
    }else{
        std::vector<Child> children;
        children.reserve(coverers[bit].size());
        for(int v:coverers[bit]){
            Child c{}; c.v=v;c.count=0;
            for(int i=0;i<nw;i++){c.u[i]=u[i]&~covers[v][i];c.count+=std::popcount(c.u[i]);}
            if(!c.count){answer=path;answer.push_back(v);return true;}
            children.push_back(c);
        }
        std::sort(children.begin(),children.end(),[](auto&a,auto&b){return a.count<b.count;});
        std::vector<size_t> kept;
        kept.reserve(children.size());
        for(size_t j=0;j<children.size();j++){
            bool skip=false;
            for(size_t k:kept)if(subset(children[k].u,children[j].u)){skip=true;break;}
            if(skip){++dominated;continue;}
            kept.push_back(j);
            path.push_back(children[j].v);
            bool found=solve(children[j].u,budget-1);
            path.pop_back();
            if(found)return true;
        }
    }
    cache.u=u;cache.hash=h;cache.budget=budget;
    return false;
}
void vec(std::ostream&out,const std::vector<int>&a){out<<"[";for(size_t i=0;i<a.size();i++){if(i)out<<",";out<<a[i];}out<<"]";}
void stats(std::ostream&out,const char*status,int mask=-1){
    out<<"{\"status\":\""<<status<<"\",\"deletion_sets_checked\":"<<cases
       <<",\"calls\":"<<calls<<",\"expanded_states\":"<<expanded<<",\"cache_hits\":"<<hits
       <<",\"dominated_children_skipped\":"<<dominated<<",\"seconds\":"<<elapsed();
    if(mask>=0){std::vector<int>rm;for(int i=0;i<n;i++)if(mask&(1<<i))rm.push_back(i+1);out<<",\"removed\":";vec(out,rm);out<<",\"chosen_external\":";vec(out,answer);}
    out<<",\"verified_deletion_masks\":";vec(out,failed_masks);out<<"}"<<std::endl;
}
int main(int argc,char**argv){
    if(argc!=5){std::cerr<<"usage: finite_cover incidence.txt max_changes seconds output.json\n";return 2;}
    std::ifstream in(argv[1]);in>>n>>maxv>>nt>>nw;
    if(nw>WORDS||nw<=0||n>20){std::cerr<<"unsupported dimensions\n";return 2;}
    maxchanges=std::stoi(argv[2]);seconds_limit=std::stod(argv[3]);
    covers.resize(maxv+1);coverers.resize(nt);
    for(int v=1;v<=maxv;v++)for(int i=0;i<nw;i++)in>>std::hex>>covers[v][i];
    if(!in){std::cerr<<"bad input\n";return 2;}
    for(int j=0;j<nt;j++)for(int v=n+1;v<=maxv;v++)if((covers[v][j/64]>>(j%64))&1)coverers[j].push_back(v);
    Bits full{};for(int i=0;i<nt;i++)full[i/64]|=1ULL<<(i%64);
    start=std::chrono::steady_clock::now();
    std::ofstream out(argv[4]);
    try{
        for(int k=0;k<=maxchanges;k++)for(int mask=0;mask<(1<<n);mask++)if(std::popcount((unsigned)mask)==k){
            Bits u=full;
            for(int v=1;v<=n;v++)if(!(mask&(1<<(v-1))))for(int i=0;i<nw;i++)u[i]&=~covers[v][i];
            path.clear();
            if(solve(u,k)){stats(out,"finite_cover_survives",mask);return 0;}
            failed_masks.push_back(mask);++cases;
            if(cases%250==0)std::cerr<<"checked "<<cases<<" deletion sets; "<<expanded<<" states; "<<elapsed()<<" seconds\n";
        }
        stats(out,"exhaustive_no_finite_cover");
    }catch(const std::runtime_error&){stats(out,"partial_time_limit");}
}
