// Based on PR 43 middle.cpp. Emit the least-blocker assignment and all
// indispensable primes. Usage: ./owners | python3 owner_hist.py
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
using U=uint64_t;
struct Hit {unsigned p,next;};
void scan(unsigned y,U n) {
    unsigned d=sqrt((long double)(n-1));
    while(U(d+1)*(d+1)<n) ++d;
    while(U(d)*d>=n) --d;
    constexpr unsigned L=1u<<19;
    unsigned z=d/2;
    vector<bool> composite(z+1), chosen(z+1), forced(z+1);
    vector<unsigned> owner(z/2+1);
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
    U count=0;
    vector<pair<unsigned,unsigned>> pairs;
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
            unsigned block=0, hits=0;
            bool ok=(y<7 || (a%3 && a%5 && a%7)) && gcd(U(a),n)==1;
            if(ok) for(unsigned i=head[a-base];i;i=links[i].next){
                unsigned p=links[i].p;
                if(owner[p/2]){
                    ++hits;
                    if(!block || p<block) block=p;
                }
            }
            if(y<=23){
                bool ref=true;
                for(U m:direct) if(gcd(n-a,m)!=1){ref=false;break;}
                assert(ref==(ok&&!block));
                if(ref) direct.push_back(n-a);
            }
            if(!ok) continue;
            if(block){
                if(hits==1) forced[block]=true;
                if(!chosen[block]){
                    unsigned b=owner[block/2];
                    assert(b<a && (a-b)%block==0 && (n-b)%block==0);
                    pairs.emplace_back(b,block);
                    chosen[block]=true;
                }
                continue;
            }
            for(unsigned i=head[a-base];i;i=links[i].next)
                owner[links[i].p/2]=a;
            if(a>1){assert(a>y); ++count;}
        }
    }
    sort(pairs.begin(),pairs.end());
    cout<<"Y "<<y<<' '<<n<<' '<<count<<' '<<pairs.size()<<'\n';
    for(auto [a,p]:pairs) cout<<a<<' '<<p<<' '<<forced[p]<<'\n';
    cout.flush();
}
int main(){
    ios::sync_with_stdio(false);
    U n=1;
    for(unsigned y:{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47}){
        n*=y; scan(y,n);
    }
}
