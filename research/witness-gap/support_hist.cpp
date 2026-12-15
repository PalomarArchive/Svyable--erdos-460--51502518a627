// g++ -O3 -std=c++17 research/middle.cpp -o /tmp/middle && /tmp/middle
// Full strict primorial middle, integer enclosures in units 10^-12.
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <algorithm>
#include <array>
#include <map>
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
// Independent tariff envelopes use integer arithmetic, with exp(-) never evaluated.
// floor/ceil(1e6 sqrt(log y)), rigorously tabulated in the replay driver.
constexpr U scale=1000000;
void scan(unsigned y,U n,U tariff){
    unsigned d=sqrt((long double)(n-1));
    while(U(d+1)*(d+1)<n) ++d;
    while(U(d)*d>=n) --d;
    const unsigned L=1u<<19;
    // Even offsets are blocked. A repeated odd-prime hit on odd offsets
    // has spacing 2p. Higher primes cannot cause any conflict.
    unsigned z=d/2;
    vector<bool> composite(z+1), used(z+1), charged(z+1), first(z+1);
    // Only odd primes > y can recur on eligible odd offsets.
    vector<unsigned> owner(z/2+1);
    vector<bool> forced(z/2+1), qual(z/2+1), hadEarlierEligible(z/2+1), hadSecondEligible(z/2+1);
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
            unsigned block=0, active=0;
            bool ok=gcd(U(a),n)==1;
            if(ok) for(unsigned i=head[a-base];i;i=links[i].next){
                unsigned p=links[i].p;
                if(used[p]) {++active; if(!block || p<block) block=p;}
            }
            if(y<=23){
                bool ref=true;
                for(U m:direct) if(gcd(n-a,m)!=1){ref=false;break;}
                assert(ref==(ok&&!block));
                if(ref) direct.push_back(n-a);
            }
            if(!ok) continue;
            if(block){
                if(active==1) forced[block/2]=true;
                // A not-yet-owned prime hitting an eligible rejected offset
                // has been delayed by the greedy history, not the anchor.
                for(unsigned i=head[a-base];i;i=links[i].next)
                    if(!used[links[i].p]){
                        unsigned ix=links[i].p/2;
                        if(hadEarlierEligible[ix]) hadSecondEligible[ix]=true;
                        hadEarlierEligible[ix]=true;
                    }
                // On these finite primorials the prefix ceiling d <= p^((log2 log2 p)^4)
                // is automatic for p>y (see PR); p <= a*y^2 is checked exactly.
                if(U(block)<=U(owner[block/2])*y*y) qual[block/2]=true;
                if(!charged[block]){
                    charged[block]=true;
                    (first[block]?one:witness).add(block);
                }
                continue;
            }
            for(unsigned i=head[a-base];i;i=links[i].next){
                unsigned p=links[i].p;
                used[p]=true; first[p]=a==1; owner[p/2]=a;
            }
            if(a>1){assert(a>y); ++count; mass.add(a);}
        }
    }
    cout<<y<<','<<d<<','<<count;
    for(auto x:{mass,witness,one}) cout<<','<<x.lo<<','<<x.hi;
    cout<<endl;
    struct P { unsigned a,p; bool lo,hi; };
    vector<P> entries;
    for(unsigned p=(y+1)|1;p<=z;p+=2) if(used[p] && owner[p/2]>y && (charged[p]||forced[p/2]))
        entries.push_back({owner[p/2],p,forced[p/2] && U(p)<=U(owner[p/2])*y*y,qual[p/2]});
    sort(entries.begin(),entries.end(),[](P a,P b){return a.a!=b.a?a.a<b.a:a.p<b.p;});
    U elo=0,ehi=0,owners=0,primes=0,essential=0,onlyM=0,onlyD=0,both=0,neither=0;
    std::array<Interval,4> classExcess{};
    std::array<Interval,3> singleLateExcess{};
    std::array<U,3> singleLateOwners{};
    std::map<unsigned,U> multiplicities;
    for(size_t i=0,j;i<entries.size();i=j){
        unsigned a=entries[i].a;
        Interval minMass, maxMass;
        unsigned ct=0;
        bool late=false;
        for(j=i;j<entries.size()&&entries[j].a==a;++j){
            auto e=entries[j];
            if(e.lo){++essential; minMass.add(e.p);}
            if(e.hi){++primes;++ct;maxMass.add(e.p);
                if(U(a)*scale>(tariff+1)*e.p) late=true;}
        }
        if(!ct) continue;
        ++owners; ++multiplicities[ct];
        U caplo=tariff*scale/a, caphi=((tariff+1)*scale+a-1)/a;
        U l=minMass.lo>caphi?minMass.lo-caphi:0;
        U h=maxMass.hi>caplo?maxMass.hi-caplo:0;
        elo+=l;ehi+=h;
        unsigned cls=(ct>1?1:0)+(late?2:0);
        classExcess[cls].lo+=l;classExcess[cls].hi+=h;
        if(ct==1 && late){
            auto it=std::find_if(entries.begin()+i,entries.begin()+j,[](P e){return e.hi;});
            assert(it!=entries.begin()+j);
            unsigned active=hadSecondEligible[it->p/2]?2:unsigned(hadEarlierEligible[it->p/2]);
            ++singleLateOwners[active];
            singleLateExcess[active].lo+=l;
            singleLateExcess[active].hi+=h;
        }
        if(maxMass.hi>caplo){
            if(ct>1 && late) ++both;
            else if(ct>1) ++onlyM;
            else if(late) ++onlyD;
            else ++neither;
        }
    }
    cout<<"excess,"<<y<<','<<owners<<','<<primes<<','<<essential<<','<<elo<<','<<ehi
        <<','<<onlyM<<','<<onlyD<<','<<both<<','<<neither
        <<",multiplicity";
    for(auto [m,c]:multiplicities) cout<<','<<m<<':'<<c;
    cout<<",excessByClass";
    for(auto x:classExcess) cout<<','<<x.lo<<':'<<x.hi;
    cout<<endl;
    cout<<"delay,"<<y;
    for(unsigned k=0;k<3;++k)
        cout<<','<<singleLateOwners[k]<<','<<singleLateExcess[k].lo<<','<<singleLateExcess[k].hi;
    cout<<endl;
}
int main(int argc,char**argv){
    cout<<"y,last,count,mLo,mHi,hLo,hHi,oneLo,oneHi"<<endl;
    U n=1;
    unsigned i=0; for(unsigned y:{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47}){
        n*=y; if(argc==2 && y>stoul(argv[1])) { ++i;continue; }
        // Integer square-root tariff bounds, certified independently in Python.
        const U tariff[] = {832554,1048147,1268636,1394958,1548513,1601545,1683215,1715936,1770732,1835019,1853102,1900241,1927063,1939381,1962179};
        scan(y,n,tariff[i++]);
    }
}


