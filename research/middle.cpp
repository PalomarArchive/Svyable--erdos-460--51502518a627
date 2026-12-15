// g++ -O3 -std=c++17 research/middle.cpp -o /tmp/middle && /tmp/middle
// Full strict primorial middle, integer enclosures in units 10^-12.
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <algorithm>
#ifdef NDEBUG
#error Keep assertions enabled
#endif
using namespace std;
using U = uint64_t;
constexpr U unit = 1000000000000ULL;
struct Interval {
    U lo=0, hi=0;
    void add(U a){lo+=unit/a; hi+=(unit+a-1)/a;}
};
struct Hit {unsigned p, next;};
void scan(unsigned y,U n){
    unsigned d=sqrt((long double)(n-1));
    while(U(d+1)*(d+1)<n) ++d;
    while(U(d)*d>=n) --d;
    const unsigned L=1u<<19;
    // Even offsets are blocked. A repeated odd-prime hit on odd offsets
    // has spacing 2p. Higher primes cannot cause any conflict.
    unsigned z=d/2;
    vector<bool> composite(z+1), used(z+1), charged(z+1), first(z+1);
    vector<vector<Hit>> events(d/L+1);
    for(unsigned p=2;p<=z;++p) if(!composite[p]){
        if(U(p)*p<=z) for(unsigned j=p*p;j<=z;j+=p) composite[j]=true;
        if(p<=y) continue;
        unsigned a=n%p;
        assert(a);
        if(!(a&1)) a+=p;
        if(a+2*p<=d) events[a/L].push_back({p,a});
    }
    vector<unsigned> head(L);
    vector<U> direct{n};
    Interval mass,witness,one;
    U count=0;
    for(unsigned base=0;base<=d;base+=L){
        unsigned end=min(base+L,d+1);
        fill(head.begin(),head.end(),0);
        vector<Hit> links(1);
        for(auto h:events[base/L]){
            unsigned a=h.next;
            for(;a<end;a+=2*h.p){
                unsigned &i=head[a-base];
                links.push_back({h.p,i}); i=links.size()-1;
            }
            if(a<=d) events[a/L].push_back({h.p,a});
        }
        vector<Hit>().swap(events[base/L]);
        for(unsigned a=base+1;a<end;a+=2){
            unsigned block=0;
            bool ok=gcd(U(a),n)==1;
            if(ok) for(unsigned i=head[a-base];i;i=links[i].next){
                unsigned p=links[i].p;
                if(used[p] && (!block || p<block)) block=p;
            }
            if(y<=23){
                bool ref=true;
                for(U m:direct) if(gcd(n-a,m)!=1){ref=false;break;}
                assert(ref==(ok&&!block));
                if(ref) direct.push_back(n-a);
            }
            if(!ok) continue;
            if(block){
                if(!charged[block]){
                    charged[block]=true;
                    (first[block]?one:witness).add(block);
                }
                continue;
            }
            for(unsigned i=head[a-base];i;i=links[i].next){
                unsigned p=links[i].p;
                used[p]=true; first[p]=a==1;
            }
            if(a>1){assert(a>y); ++count; mass.add(a);}
        }
    }
    cout<<y<<','<<d<<','<<count;
    for(auto x:{mass,witness,one}) cout<<','<<x.lo<<','<<x.hi;
    cout<<endl;
}
int main(){
    cout<<"y,last,count,mLo,mHi,hLo,hHi,oneLo,oneHi"<<endl;
    U n=1;
    for(unsigned y:{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47}){
        n*=y;scan(y,n);
    }
}
