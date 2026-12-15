#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error assertions required
#endif
using U=uint64_t; using P=uint32_t;
struct Event {P p,a;};
struct Link {P p,next;};
// state bits: acquired, offset-one, least-chosen, singleton-forced
constexpr unsigned A=1,Z=2,L=4,F=8;
void scan(P y,U n,const vector<P>& small){
    P d=sqrtl(n-1); while(U(d+1)*(d+1)<n)++d; while(U(d)*d>=n)--d;
    constexpr P W=1<<20; P z=d/2;
    vector<bool> composite(z/2+1);
    vector<unsigned char> st(z/2+1);
    vector<vector<Event>> events(d/W+1);
    for(P p=3;p<=z;p+=2)if(!composite[p/2]){
        if(U(p)*p<=z)for(U j=U(p)*p;j<=z;j+=2*p)composite[j/2]=true;
        if(p<=y)continue;
        P a=n%p; assert(a); if(!(a&1))a+=p;
        if(U(a)+2*p<=d)events[a/W].push_back({p,a});
    }
    vector<bool>().swap(composite);
    vector<P> head(W/2); vector<unsigned char> ok(W/2);
    vector<P> candidates; // d, prime count, followed by primes
    vector<U> direct{n};
    U selected=0,rejected=0,lc=0,fc=0,candidate_count=0;
    for(P base=0;base<=d;base+=W){
        P end=min(base+W,d+1), m=(end-base)/2;
        fill(ok.begin(),ok.begin()+m,1); fill(head.begin(),head.begin()+m,0);
        for(P p:small) if(p>2){
            P a=base+(p-base%p)%p; if(!(a&1))a+=p;
            for(;a<end;a+=2*p)ok[(a-base)/2]=0;
        }
        vector<Link> links(1);
        for(auto h:events[base/W]){
            P a=h.a;
            for(;a<end;a+=2*h.p)if(ok[(a-base)/2]){
                P &i=head[(a-base)/2]; links.push_back({h.p,i});i=links.size()-1;
            }
            if(a<=d)events[a/W].push_back({h.p,a});
        }
        vector<Event>().swap(events[base/W]);
        for(P k=0;k<m;++k){
            P a=base+2*k+1;
            if(!ok[k])continue;
            P block=0,hits=0; bool covered=false;
            for(P i=head[k];i;i=links[i].next){P p=links[i].p;auto s=st[p/2];if(s&A){++hits;if(!block||p<block)block=p;covered|=bool(s&(F|Z));}}
            if(y<=23){bool ref=true;for(U v:direct)if(gcd(n-a,v)>1){ref=false;break;}assert(ref==!block);if(ref)direct.push_back(n-a);}
            if(block){++rejected;auto &s=st[block/2];if(!(s&L)){s|=L;if(!(s&Z))++lc;}
                if(hits==1){if(!(s&F)){s|=F;if(!(s&Z))++fc;}}
                else if(!covered){++candidate_count;candidates.push_back(a);candidates.push_back(hits);for(P i=head[k];i;i=links[i].next){P p=links[i].p;if(st[p/2]&A)candidates.push_back(p);}}
            }else{if(a>1){assert(a>y);++selected;}for(P i=head[k];i;i=links[i].next){auto &s=st[links[i].p/2];assert(!(s&A));s=A|(a==1?Z:0);}}
        }
    }
    U residual=0;vector<P> opt;
    for(size_t i=0;i<candidates.size();){P a=candidates[i++],k=candidates[i++];bool cover=false;for(P j=0;j<k;++j)cover|=bool(st[candidates[i+j]/2]&(F|Z));if(!cover){++residual;cout<<"EDGE,"<<y<<','<<a;vector<P> ps(candidates.begin()+i,candidates.begin()+i+k);sort(ps.begin(),ps.end());for(P p:ps)cout<<','<<p;cout<<'\n';}i+=k;}
    for(P p=3;p<=z;p+=2){auto s=st[p/2];if((s&L)&&!(s&(F|Z)))opt.push_back(p);}
    assert(lc>=fc&&lc-fc==opt.size());
    cout<<"SUMMARY,"<<y<<','<<d<<','<<selected<<','<<rejected<<','<<lc<<','<<fc<<','<<candidate_count<<','<<residual;for(P p:opt)cout<<','<<p;cout<<endl;
}
int main(int argc,char**argv){P maxy=argc>1?stoi(argv[1]):47;U n=1;vector<P> small;for(P y:{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47}){n*=y;small.push_back(y);if(y<=maxy)scan(y,n,small);}}
