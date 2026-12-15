// Strict primorial middle; segmented event scan derived from PR43 middle.cpp.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
#ifdef NDEBUG
#error assertions required
#endif
using namespace std; using U=uint64_t; constexpr U unit=1000000000000000ULL;
struct I{U lo=0,hi=0;void add(U p){lo+=unit/p;hi+=(unit+p-1)/p;}void add(I x){lo+=x.lo;hi+=x.hi;}};
struct Hit{unsigned p,next;};struct Owner{unsigned a,c=0,minp=0,f=0;I h,m;};struct Bin{U owners=0,primes=0;I h,m,w;};
void scan(unsigned y,U n){unsigned d=sqrt((long double)(n-1));while(U(d+1)*(d+1)<n)++d;while(U(d)*d>=n)--d;const unsigned L=1u<<19,z=d/2;
vector<bool> composite(z+1),charged(z+1),mandatory(z+1);vector<unsigned> owner(z+1);vector<vector<Hit>> events(d/L+1);
for(unsigned p=2;p<=z;++p)if(!composite[p]){if(U(p)*p<=z)for(unsigned j=p*p;j<=z;j+=p)composite[j]=true;if(p<=y)continue;unsigned a=n%p;assert(a);if(!(a&1))a+=p;if(a+2*p<=d)events[a/L].push_back({p,a});}
vector<unsigned> head(L);vector<U> direct{n};vector<Owner> os{{0},{1}};I mass;
for(unsigned base=0;base<=d;base+=L){unsigned end=min(base+L,d+1);fill(head.begin(),head.end(),0);vector<Hit> links(1);for(auto h:events[base/L]){unsigned a=h.next;for(;a<end;a+=2*h.p){unsigned &i=head[a-base];links.push_back({h.p,i});i=links.size()-1;}if(a<=d)events[a/L].push_back({h.p,a});}vector<Hit>().swap(events[base/L]);
for(unsigned a=base+1;a<end;a+=2){unsigned block=0,hits=0;bool ok=gcd(U(a),n)==1;if(ok)for(unsigned i=head[a-base];i;i=links[i].next){unsigned p=links[i].p;if(owner[p]){++hits;if(!block||p<block)block=p;}}
if(y<=23){bool ref=true;for(U m:direct)if(gcd(n-a,m)!=1){ref=false;break;}assert(ref==(ok&&!block));if(ref)direct.push_back(n-a);}if(!ok)continue;
if(block){auto &o=os[owner[block]];assert(o.a<a&&(a-o.a)%block==0);if(!charged[block]){charged[block]=true;++o.c;o.h.add(block);if(!o.minp||block<o.minp)o.minp=block;}if(hits==1&&!mandatory[block]){mandatory[block]=true;++o.f;o.m.add(block);}continue;}
unsigned id=1;if(a>1){assert(a>y);id=os.size();os.push_back({a});mass.add(a);}for(unsigned i=head[a-base];i;i=links[i].next){unsigned p=links[i].p;assert(!owner[p]);owner[p]=id;}}}
map<pair<unsigned,unsigned>,Bin> bins;I total,forced;U fc=0;unsigned maxc=0;long double maxload=0,t=sqrtl(logl(y)),elo=0,ehi=0,flo=0,fhi=0;
for(size_t i=2;i<os.size();++i){auto &o=os[i];unsigned b=0;if(o.minp)while(U(o.minp)*(U(1)<<b)<o.a)++b;auto &v=bins[{o.c,b}];++v.owners;v.primes+=o.c;v.h.add(o.h);v.m.add(o.m);v.w.add(o.a);total.add(o.h);forced.add(o.m);fc+=o.f;maxc=max(maxc,o.c);maxload=max(maxload,(long double)o.a*o.h.hi/unit);assert(o.m.hi<=o.h.hi);if(o.c){elo+=max(0.L,(long double)o.h.lo/unit-t/o.a);ehi+=max(0.L,(long double)o.h.hi/unit-t/o.a);}if(o.f){flo+=max(0.L,(long double)o.m.lo/unit-t/o.a);fhi+=max(0.L,(long double)o.m.hi/unit-t/o.a);}}
cout<<"SUMMARY,"<<y<<','<<d<<','<<os.size()-2<<','<<mass.lo<<','<<mass.hi<<','<<total.lo<<','<<total.hi<<','<<forced.lo<<','<<forced.hi<<','<<fc<<','<<maxc<<','<<(double)maxload<<','<<(double)elo<<','<<(double)ehi<<','<<(double)flo<<','<<(double)fhi<<'\n';for(auto [k,v]:bins)cout<<"BIN,"<<y<<','<<k.first<<','<<k.second<<','<<v.owners<<','<<v.primes<<','<<v.h.lo<<','<<v.h.hi<<','<<v.m.lo<<','<<v.m.hi<<','<<v.w.lo<<','<<v.w.hi<<'\n';cout<<flush;}
int main(int argc,char**argv){unsigned maxy=argc>1?stoi(argv[1]):47;U n=1;cout.precision(12);cout<<"# SUMMARY,Y,D,owners,Mlo,Mhi,Hlo,Hhi,Flo,Fhi,forced_count,max_count,max_load_upper,Elo_est,Ehi_est,forced_Elo_est,forced_Ehi_est\n# BIN,Y,multiplicity,ceil_log2_max_delay_nonnegative,owners,primes,Hlo,Hhi,Flo,Fhi,Mlo,Mhi; integer units 1e-15; E columns floating diagnostics only\n";for(unsigned y:{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47}){n*=y;if(y<=maxy)scan(y,n);}}
