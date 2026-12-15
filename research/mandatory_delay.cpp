// Complete strict primorial middle through Y=37, no sampling.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#ifdef NDEBUG
#error assertions required
#endif
using namespace std; using U=uint64_t; using P=uint32_t; using I=__int128_t;
constexpr U unit=1000000000000ULL;
struct Bounds {U lo=0,hi=0;void add(U num,U den){assert(den);I x=I(unit)*num;lo+=x/den;hi+=(x+den-1)/den;}};
void single(Bounds &b,P p,P a){if(U(a)>2*U(p))b.add(a-2*U(p),U(a)*p);}
struct Link{P p,next;};struct State{P first=0,owner=0,repeat=0,priv=0;};
void scan(P y,U n){
 P d=sqrtl(n-1);while(U(d+1)*(d+1)<n)++d;while(U(d)*d>=n)--d;
 P z=d/2;vector<bool> composite(z+1),ok(d+1);vector<State> st(z+1);vector<P> head(d+1);vector<Link> links(1);
 for(P a=1;a<=d;a+=2)ok[a]=gcd(U(a),n)==1;
 for(P p=3;p<=z;p+=2)if(!composite[p]){
  if(U(p)*p<=z)for(U j=U(p)*p;j<=z;j+=2*p)composite[j]=true;
  if(p<=y)continue;P a=n%p;assert(a);if(!(a&1))a+=p;
  for(;a<=d;a+=2*p)if(ok[a]){links.push_back({p,head[a]});head[a]=links.size()-1;}}
 vector<U> direct{n};U selected=0,rejected=0;
 for(P a=1;a<=d;a+=2){if(!ok[a])continue;P hits=0,block=0;
  for(P i=head[a];i;i=links[i].next){P p=links[i].p;auto &s=st[p];if(!s.first)s.first=a;if(s.owner){assert(s.owner<a);if(!s.repeat)s.repeat=a;++hits;block=p;}}
  if(y<=23){bool ref=true;for(U v:direct)if(gcd(n-a,v)>1){ref=false;break;}assert(ref==!hits);if(ref)direct.push_back(n-a);}
  if(hits){++rejected;if(hits==1&&!st[block].priv)st[block].priv=a;}
  else{if(a>1){assert(a>y);++selected;}for(P i=head[a];i;i=links[i].next){auto &s=st[links[i].p];assert(!s.owner);s.owner=a;}}
 }
 Bounds mass,anchor,individual;U count=0,late=0,delayed=0,anchorheavy=0;P firstlate=0;vector<pair<P,P>> owned;
 for(P p=3;p<=z;p+=2){auto s=st[p];if(!s.priv||s.owner<=1)continue;assert(s.first&&s.first<=s.owner&&s.owner<s.repeat&&s.repeat<=s.priv&&s.priv<=d);assert((s.owner-s.first)%p==0&&(s.repeat-s.owner)%p==0&&(s.priv-s.owner)%p==0);++count;mass.add(1,p);single(anchor,p,s.first);single(individual,p,s.owner);if(s.first<s.owner)++delayed;if(U(s.first)>2*U(p))++anchorheavy;if(s.priv>s.repeat){++late;if(!firstlate)firstlate=p;}owned.push_back({s.owner,p});}
 sort(owned.begin(),owned.end());Bounds grouped;U maxk=0,multi=0;
 for(size_t i=0;i<owned.size();){P a=owned[i].first;size_t j=i;Bounds h;while(j<owned.size()&&owned[j].first==a){h.add(1,owned[j].second);++j;}Bounds c;c.add(2,a);grouped.lo+=h.lo>c.hi?h.lo-c.hi:0;grouped.hi+=h.hi>c.lo?h.hi-c.lo:0;maxk=max(maxk,U(j-i));if(j-i>1)multi+=j-i;i=j;}
 cout<<"SUMMARY,"<<y<<','<<d<<','<<selected<<','<<rejected<<','<<count<<','<<mass.lo<<','<<mass.hi<<','<<anchor.lo<<','<<anchor.hi<<','<<individual.lo<<','<<individual.hi<<','<<grouped.lo<<','<<grouped.hi<<','<<delayed<<','<<anchorheavy<<','<<late<<','<<multi<<','<<maxk<<'\n';
 if(firstlate){auto s=st[firstlate];cout<<"LATE,"<<y<<','<<firstlate<<','<<s.first<<','<<s.owner<<','<<s.repeat<<','<<s.priv<<'\n';}
}
int main(){U n=1;for(P y:{2,3,5,7,11,13,17,19,23,29,31,37}){n*=y;scan(y,n);}}
