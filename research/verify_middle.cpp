// Independent replay: materialize every prime hit on an eligible mark,
// then cross off future offsets instead of checking owners on demand.
// g++ -std=c++17 -O3 research/verify_middle.cpp -o /tmp/check && /tmp/check < research/middle.csv
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <vector>
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
using U=uint64_t;
struct Link {unsigned p, prev;};
int main(){
    string line; getline(cin,line);
    U n=1;
    unsigned y=1;
    while(getline(cin,line)){
        replace(line.begin(),line.end(),',',' ');
        istringstream row(line);
        U level,d,count,lo,hi,h0,h1,o0,o1;
        if(!(row>>level>>d>>count>>lo>>hi>>h0>>h1>>o0>>o1)) return 2;
        do {++y;} while([&](){
            for(unsigned i=2;i*i<=y;++i) if(y%i==0)return true;
            return false;}());
        assert(y==level);
        n*=y;
        assert(d*d<n && n<=(d+1)*(d+1));
        // One bit per offset, compact ordinal via word rank.
        vector<U> bits(d/64+1,~U(0));
        for(unsigned i=2;i<=y;++i) if(n%i==0)
            for(unsigned a=0;a<=d;a+=i) bits[a/64]&=~(U(1)<<(a%64));
        vector<unsigned> rank(bits.size()+1);
        for(unsigned i=0;i<bits.size();++i) rank[i+1]=rank[i]+__builtin_popcountll(bits[i]);
        auto active=[&](unsigned a){return (bits[a/64]>>(a%64))&1;};
        auto index=[&](unsigned a){return rank[a/64]+__builtin_popcountll(bits[a/64]&((U(1)<<(a%64))-1));};
        vector<unsigned> head(rank.back());
        vector<Link> links(1);
        links.reserve(2*rank.back());
        vector<bool> composite(d+1);
        for(unsigned p=2;p<=d;++p) if(!composite[p]){
            if(U(p)*p<=d) for(unsigned i=p*p;i<=d;i+=p) composite[i]=true;
            if(p<=y) continue;
            for(unsigned a=n%p;a<=d;a+=p) if(active(a)){
                unsigned &h=head[index(a)];
                links.push_back({p,h}); h=links.size()-1;
            }
        }
        vector<bool> dead(d+1);
        U cnt=0,left=0,right=0,rough=0;
        for(unsigned a=1;a<=d;++a) if(active(a)&&!dead[a]){
            bool forced=true;
            for(unsigned j=head[index(a)];j;j=links[j].prev){
                unsigned p=links[j].p;
                assert((n-a)%p==0);
                if(p<=a) forced=false;
                for(unsigned t=a+p;t<=d;t+=p) dead[t]=true;
            }
            if(a<=y){assert(a==1);continue;}
            ++cnt; rough+=forced;
            left+=1000000000000ULL/a;
            right+=999999999999ULL/a+1;
        }
        assert(count==cnt && left==lo && right==hi);
        cout<<level<<" selected "<<cnt<<" rough "<<rough<<" proper "<<cnt-rough<<endl;
    }
    assert(y==47);
}
